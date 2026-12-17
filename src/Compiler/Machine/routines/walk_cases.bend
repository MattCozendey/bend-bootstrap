# compiler: layer B4, the proof of walk.spec: the Lam and Mat cases
# ================================================================
#
# The Lam and Mat cases of FN.walk (Machine/impl.bend), each proving wk.Rec
# for its term with the induction hypothesis as a parameter.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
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

def wc.lam_else() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(5n, Mc.M.g(1n)),
    Mc.M.set(7n, Mc.M.q(Mc.M.g(5n))),
    Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(5n))),
    Mc.M.set(8n, Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)))),
    Mc.M.when(Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
      Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data()))),
    Mc.M.if(Mc.M.g(8n), Mc.M.do([
      Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
      Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
      Mc.M.set(2n, Mc.M.g(5n)),
      Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
      Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
      Mc.M.set(4n, Mc.M.c(3)))])


def wc.lam_lives_as(p: Bk.Quan, q: Bk.Quan) ->
  {U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))) == El.Quan.lives_as(p, q) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def wc.lam_hn(+a: Nat, +s: Nat, +p: Nat, +q: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, 1n+s), q)), 2n+n) == True{} : Bool},
  +hp: {Nat.is_le(p, 2n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s), p)), 2n+n) == True{} : Bool}:
  +h1 = Wk.wk.nat_add_le_r(Nat.mul(2n, s), p, 2n, N.toT(Nat.is_le(p, 2n), hp))
  +e1 = Equal.trans(Nat, Nat.add(Nat.mul(2n, s), 2n), 2n+Nat.mul(2n, s), Nat.mul(2n, 1n+s),
    Wk.wk.nat_add_comm(Nat.mul(2n, s), 2n),
    Equal.sym(Nat, Nat.mul(2n, 1n+s), Nat.add(Nat.mul(2n, 1n), Nat.mul(2n, s)), Wk.wk.nat_mul2_add(1n, s)))
  +h2 = N.le_rw_r(Nat.add(Nat.mul(2n, s), p), Nat.add(Nat.mul(2n, s), 2n), Nat.mul(2n, 1n+s), e1, h1)
  +h3 = Wk.wk.nat_add_le_r(a, Nat.add(Nat.mul(2n, s), p), Nat.mul(2n, 1n+s), h2)
  +h4 = N.le_add_r(Nat.mul(2n, 1n+s), q)
  +h5 = Wk.wk.nat_add_le_r(a, Nat.mul(2n, 1n+s), Nat.add(Nat.mul(2n, 1n+s), q), h4)
  +h6 = N.le_trans(Nat.add(a, Nat.add(Nat.mul(2n, s), p)), Nat.add(a, Nat.mul(2n, 1n+s)),
    Nat.add(a, Nat.add(Nat.mul(2n, 1n+s), q)), h3, h5)
  +h7 = N.le_trans(Nat.add(a, Nat.add(Nat.mul(2n, s), p)), Nat.add(a, Nat.add(Nat.mul(2n, 1n+s), q)),
    2n+n, h6, N.toLe(Nat.add(a, Nat.add(Nat.mul(2n, 1n+s), q)), 2n+n, hn))
  Wk.wk.fromT(Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, s), p)), 2n+n), h7)

def wc.store_wr(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +k: Nat, +ec: Cr.Cir.Expr, +ev: Cr.Cir.Expr,
  +rest: Cr.Cir.Stmt, M: Cr.Cir.State, +RS: List<&2, U32>, +b: Nat, -Q: Cr.Cir.State -> Type,
  +c: U32, +v: U32,
  +hc: {Cr.Cir.eval.in(in_func, ec, Wk.wk.with_regs(M, RS)) == Some{c} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval.in(in_func, ev, Wk.wk.with_regs(M, RS)) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == True{} : Bool},
  t: Lg.Tot.go(funcs, in_func, rest, Wk.wk.with_regs(Lg.St.store(M, k, c, v), RS), b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.store{k, ec, ev}, rest}, Wk.wk.with_regs(M, RS), b, Q, Lg.No):
  match M:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.tot_store_seq(funcs, in_func, k, ec, ev, rest,
        Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn},
        b, Q, Lg.No, c, v, hc, hv, hi, t)

def wc.tot_nop_after(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +b: Nat, -Q: Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, in_func, s, st, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{s, Cr.Cir.Stmt.nop{}}, st, b, Q, Lg.No):
  t2 = Lg.tot.wk.go(funcs, in_func, s, st, b, b, Q,
    x => Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.nop{}, x, b, Q, Lg.No), Lg.No, Lg.No,
    Wk.wk.nat_le_refl(b), x => q => Wk.wk.tot_nop(funcs, in_func, x, b, Q, Lg.No, q), k => x => h => h, t)
  Lg.tot.seq.go(funcs, in_func, s, Cr.Cir.Stmt.nop{}, st, b, Q, Lg.No, t2)

def wc.lam_then(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +p: Bk.Quan, +f: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lam{p, f}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +bq: Bk.Quan, +bk: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32,
  +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{bq, bk, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Lam{p, f})), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +h5x: {r5 == ca : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.do([
      Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
      Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
      Mc.M.set(2n, Mc.M.g(5n)),
      Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
      Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, [r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{bq, bk, ax}, e}, rest), s3), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{bq, bk, ax} : A.Ag}
      +scL = {[r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] : List<&2, U32>}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wf = A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest)
      -Q0 = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, wf, s2) : Cr.Cir.State -> Type}
      -CONT = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q0, Lg.No) : Cr.Cir.State -> Type}
      +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
      +S0 = Wk.wk.with_regs(s, RS0)
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs_f, hs)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs_f, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs_f, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs_f, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +hca_cell = Wk.wk.chs_con_cell(x, stH, ag, rest, ca, hgo)
      +hca_own = Wk.wk.chs_con_own(x, stH, ag, rest, ca, hgo)
      +hic = Wk.wk.hic(x, s, cregs, L, rs, fs, chs_f, tc, hs, himg)
      +etg7 = Wk.wk.tag_of(x, s, tc, Bk.Term.Lam{p, f}, 7, {==}, hat, {==})
      +hbit = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(s), tc), 7, etg7) :
          {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(s), tc)), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(s), tc), 7, etg7) :
          {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(Lg.St.cells(s), tc), Mc.T.con()) == False{} : Bool}}
      +h307 = Wk.wk.imgok_im_ge(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, stH, hfix))
      +tc_f = Hp.Fd(2n, Lg.St.cells(s), tc)
      +ca_nxt = Hp.Fd(1n, Lg.St.cells(s), ca)
      +s2 = {Lg.St.store(s, 1n, ca, ce) : Cr.Cir.State}
      +hag = I.img.store(x, Lg.St.cells(s), ca, 1n, ce,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(1n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)),
          Wk.wk.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), ca, Wk.wk.fix_im_lt_fi(x, stH, hfix),
            K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, Lg.St.next(s)), hca_own))))
      +hnx = {Wk.wk.u32_le_refl(Lg.St.next(s)) : {U32.is_le(Lg.St.next(s), Lg.St.next(s2)) == True{} : Bool}}
      +hs2 = Wk.wk.h_move_arg(x, stH, L, rs, fs, chs, ce, e, ca, ag, rest, hs)
      +estat = Wk.wk.stat_store_non0(s, 1n, ca, ce, {==}, {==})
      +hst2 = Equal.trans(Bool, Nat.is_le(R.Stat(s2), R.Stat(st0)), Nat.is_le(R.Stat(s), R.Stat(st0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(s2), R.Stat(s), estat), hst)
      +hfx2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(s2), Lg.St.fixed(s), Lg.St.fixed(st0),
        Lg.fixed.store(s, 1n, ca, ce), hfx)
      +hout2 = {hout : {Lg.St.out(s2) == Lg.St.out(st0) : List<&2, Word(8n)>}}
      +houtn2 = {houtn : {Lg.St.outn(s2) == Lg.St.outn(st0) : U32}}
      +hn2 = wc.lam_hn(List.length(&2, U32, L), Pg.Term.size(f), Wk.wk.pot(rest),
        Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}), N, hn, Wk.wk.pot_le2(rest))
      +hlt = Wk.wk.nat_lt_of_le_succ(Pg.Term.size(f), Pg.Term.size(Bk.Term.Lam{p, f}), N.le_refl(1n+Pg.Term.size(f)))
      +hg5_0 = Wk.wk.wr_g(True{}, s, RS0, 5n)
      +hg5 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(5n), S0), Some{r5}, Some{ca}, hg5_0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, r5, ca, h5x))
      +hf1 = Wk.wk.eval_field(True{}, 1n, Mc.M.g(5n), S0, ca, hg5, hca_cell)
      +RS1 = Wk.wk.RS(tc, ca_nxt, ce, n, 0, scL)
      +S1 = Wk.wk.with_regs(s, RS1)
      +hg5_1 = Wk.wk.wr_g(True{}, s, RS1, 5n)
      +hg5_s1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(5n), S1), Some{r5}, Some{ca}, hg5_1,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, r5, ca, h5x))
      +hg2_s1 = Wk.wk.wr_g(True{}, s, RS1, 2n)
      +RS2b = Wk.wk.RS(tc, ca_nxt, ca, n, 0, scL)
      +S2b = Wk.wk.with_regs(s2, RS2b)
      +hg5_2b = Wk.wk.wr_g(True{}, s2, RS2b, 5n)
      +hg5_s2b = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(5n), S2b), Some{r5}, Some{ca}, hg5_2b,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, r5, ca, h5x))
      +RS3b = Wk.wk.RS(tc, ca_nxt, ca, 1n+n, 0, scL)
      +S3b = Wk.wk.with_regs(s2, RS3b)
      +hg3_2b = Wk.wk.wr_g(True{}, s2, RS2b, 3n)
      +hadd = Wk.wk.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.g(3n), Mc.M.c(1), S2b, U32.from_nat(n), 1, hg3_2b, {==})
      +hen1 = Equal.trans(U32, U32.add(U32.from_nat(n), 1), U32.inc(U32.from_nat(n)), U32.from_nat(1n+n),
        Wk.wk.u32_add_one(U32.from_nat(n)), {==})
      +he3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.add(Mc.M.g(3n), Mc.M.c(1)), S2b),
        Some{U32.add(U32.from_nat(n), 1)}, Some{U32.from_nat(1n+n)}, hadd,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(U32.from_nat(n), 1), U32.from_nat(1n+n), hen1))
      +RSf = Wk.wk.RS(tc_f, ca_nxt, ca, 1n+n, 0, scL)
      +hg0_3b = Wk.wk.wr_g(True{}, s2, RS3b, 0n)
      +hf0_raw = Wk.wk.eval_field(True{}, 2n, Mc.M.g(0n), Wk.wk.with_regs(s2, RS3b), tc, hg0_3b, hic)
      +ef_tc = Wk.wk.fd_store_other_field(Lg.St.cells(s), 1n, ca, ce, 2n, tc, {==}, {==}, {==})
      +he0 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), Wk.wk.with_regs(s2, RS3b)),
        Some{Hp.Fd(2n, Lg.St.cells(s2), tc)}, Some{tc_f}, hf0_raw,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, Lg.St.cells(s2), tc), tc_f, ef_tc))
      Wk.wk.pair_t_elim({Hp.V.img(x, Lg.St.cells(s), tc_f) == True{} : Bool},
        {Hp.V.is(Hp.V.at(x, s, tc_f, 0n), f) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), tc_f), x) == True{} : Bool},
        Lg.Tot.go(funcs, True{},
          Mc.M.do([
            Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
            Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
            Mc.M.set(2n, Mc.M.g(5n)),
            Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
            Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
          S0, b, CONT, Lg.No),
        Wk.wk.img_child_2(x, s, tc, Bk.Term.Lam{p, f}, f, h307, himg, hat, hwin, hbit, hncon, {==}),
        himg_f => pbc =>
          Wk.wk.pair_t_elim({Hp.V.is(Hp.V.at(x, s, tc_f, 0n), f) == True{} : Bool},
            {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), tc_f), x) == True{} : Bool},
            Lg.Tot.go(funcs, True{},
              Mc.M.do([
                Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
                Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                Mc.M.set(2n, Mc.M.g(5n)),
                Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
              S0, b, CONT, Lg.No),
            pbc, hat_f => hwin_f => (
              hk = Wk.wk.img_keep(x, s, s2, tc_f, f, h307, himg_f, hat_f, hwin_f, hag, hnx)
              Wk.wk.pair_t_elim({Hp.V.img(x, Lg.St.cells(s2), tc_f) == True{} : Bool},
                {Hp.V.is(Hp.V.at(x, s2, tc_f, 0n), f) == True{} : Bool} &
                {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), tc_f), x) == True{} : Bool},
                Lg.Tot.go(funcs, True{},
                  Mc.M.do([
                    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
                    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                    Mc.M.set(2n, Mc.M.g(5n)),
                    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                    Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                  S0, b, CONT, Lg.No),
                hk, himg2 => pbc2 =>
                  Wk.wk.pair_t_elim({Hp.V.is(Hp.V.at(x, s2, tc_f, 0n), f) == True{} : Bool},
                    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), tc_f), x) == True{} : Bool},
                    Lg.Tot.go(funcs, True{},
                      Mc.M.do([
                        Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
                        Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                        Mc.M.set(2n, Mc.M.g(5n)),
                        Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                        Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                      S0, b, CONT, Lg.No),
                    pbc2, hat2 => hwin2 => (
                      ih_res = ih(f, hlt, s2, L, tc_f, ca, Con{ag, e}, ca_nxt, rest, scL, hs2, {==},
                        himg2, hat2, hwin2, hn2, hhw, hst2, hfx2, hout2, houtn2)
                      Wk.wk.set_wr(funcs, True{}, 1n, Mc.M.f(1n, Mc.M.g(5n)),
                        Mc.M.do([
                          Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                          Mc.M.set(2n, Mc.M.g(5n)),
                          Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                          Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                        s, RS0, b, CONT, ca_nxt, hf1, {==},
                        wc.store_wr(funcs, True{}, 1n, Mc.M.g(5n), Mc.M.g(2n),
                          Mc.M.do([
                            Mc.M.set(2n, Mc.M.g(5n)),
                            Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                            Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                          s, RS1, b, CONT, ca, ce, hg5_s1, hg2_s1, hca_cell,
                          Wk.wk.set_wr(funcs, True{}, 2n, Mc.M.g(5n),
                            Mc.M.do([Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))), Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                            s2, RS1, b, CONT, ca, hg5_s2b, {==},
                            Wk.wk.set_wr(funcs, True{}, 3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1)),
                              Mc.M.do([Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                              s2, RS2b, b, CONT, U32.from_nat(1n+n), he3, {==},
                              Wk.wk.set_wr(funcs, True{}, 0n, Mc.M.f(2n, Mc.M.g(0n)),
                                Cr.Cir.Stmt.nop{}, s2, RS3b, b, CONT, tc_f, he0, {==},
                                Wk.wk.tot_nop(funcs, True{}, Wk.wk.with_regs(s2, RSf), b, CONT, Lg.No, ih_res))))))
                    ))))))

def wc.lam_binds_when_f(p: Bk.Quan, q: Bk.Quan, +ax: Bk.Term,
  +hz: {U32.is_zero(U32.and(Bool.to_u32(El.Quan.lives_as(p, q)), Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)))) == True{} : Bool}) ->
  {El.Quan.lives_as(p, q) == El.Quan.binds(p, q, ax) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({True{} == El.Term.is_data(ax) : Bool}, hz)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      K.bool.ff({True{} == El.Term.is_data(ax) : Bool}, hz)

def wc.lam_binds_when_t(p: Bk.Quan, q: Bk.Quan, +ax: Bk.Term,
  +hnz: {U32.is_zero(U32.and(Bool.to_u32(El.Quan.lives_as(p, q)), Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)))) == False{} : Bool}) ->
  {El.Term.is_data(ax) == El.Quan.binds(p, q, ax) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      K.bool.tf({El.Term.is_data(ax) == True{} : Bool}, hnz)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      K.bool.tf({El.Term.is_data(ax) == True{} : Bool}, hnz)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.tf({El.Term.is_data(ax) == True{} : Bool}, hnz)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def wc.wx_cell(+st: Cr.Cir.State, +L: List<&2, U32>, +x: Hp.Cx, +ca: U32, +tw: Bk.Term,
  p: {K.Mem(L, ca) == True{} : Bool} &
     ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, tw) == True{} : Bool} &
      ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool} &
       ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool} &
        {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool})))) ->
  {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool}:
  match p:
    case Tuple{_, p1}:
      match p1:
        case Tuple{_, p2}:
          match p2:
            case Tuple{_, p3}:
              match p3:
                case Tuple{_, hc}:
                  hc

def wc.lam_if(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +p: Bk.Quan, +f: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lam{p, f}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +bq: Bk.Quan, +bk: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32,
  +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{bq, bk, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Lam{p, f})), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +h5x: {r5 == ca : U32},
  +h8x: {r8 == Bool.to_u32(El.Quan.binds(p, bq, ax)) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.if(Mc.M.g(8n), Mc.M.do([
      Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
      Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
      Mc.M.set(2n, Mc.M.g(5n)),
      Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
      Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
      Mc.M.set(4n, Mc.M.c(3))),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, [r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{A.Ag{bq, bk, ax}, rest}), s3), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{bq, bk, ax} : A.Ag}
      +scL = {[r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] : List<&2, U32>}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wf = A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest)
      +wlam = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{ag, rest})
      +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
      +S0 = Wk.wk.with_regs(s, RS0)
      +h8_0 = Wk.wk.wr_g(True{}, s, RS0, 8n)
      +hg8 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(8n), S0), Some{r8},
        Some{Bool.to_u32(El.Quan.binds(p, bq, ax))}, h8_0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, r8, Bool.to_u32(El.Quan.binds(p, bq, ax)), h8x))
      K.bool.case(El.Quan.binds(p, bq, ax),
        Lg.Tot.go(funcs, True{},
          Mc.M.if(Mc.M.g(8n), Mc.M.do([
            Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
            Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
            Mc.M.set(2n, Mc.M.g(5n)),
            Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
            Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
            Mc.M.set(4n, Mc.M.c(3))),
          S0, b,
          s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
            s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, wlam, s3), Lg.No), Lg.No),
        ht => (
          %Equal.sym(Bool, El.Quan.binds(p, bq, ax), True{}, ht) :
            Lg.Tot.go(funcs, True{},
              Mc.M.if(Mc.M.g(8n), Mc.M.do([
                Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
                Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                Mc.M.set(2n, Mc.M.g(5n)),
                Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                Mc.M.set(4n, Mc.M.c(3))),
              S0, b,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
                s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
                  A.AM.walk.if(_, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest)), s3), Lg.No), Lg.No)
          +h8eq1 = Equal.trans(U32, r8, Bool.to_u32(El.Quan.binds(p, bq, ax)), 1, h8x,
            Equal.cong(Bool, U32, z => Bool.to_u32(z), El.Quan.binds(p, bq, ax), True{}, ht))
          +hg8t = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(8n), S0), Some{r8}, Some{1}, h8_0,
            Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, r8, 1, h8eq1))
          -Qt = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, wf, s2) : Cr.Cir.State -> Type}
          -CONTt = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Qt, Lg.No) : Cr.Cir.State -> Type}
          t_then = wc.lam_then(extra, x, cregs, rs, fs, chs, st0, N, p, f, ih, s, L, tc, ce, e, ca,
            bq, bk, ax, rest, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
            hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, h5x)
          Wk.wk.tot_if_t(funcs, True{}, Mc.M.g(8n), Mc.M.do([
            Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
            Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
            Mc.M.set(2n, Mc.M.g(5n)),
            Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
            Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
            Mc.M.set(4n, Mc.M.c(3)), S0, b, CONTt, Lg.No, 1, hg8t, {==}, t_then)),
        hf => (
          %Equal.sym(Bool, El.Quan.binds(p, bq, ax), False{}, hf) :
            Lg.Tot.go(funcs, True{},
              Mc.M.if(Mc.M.g(8n), Mc.M.do([
                Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
                Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                Mc.M.set(2n, Mc.M.g(5n)),
                Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
                Mc.M.set(4n, Mc.M.c(3))),
              S0, b,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
                s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
                  A.AM.walk.if(_, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest)), s3), Lg.No), Lg.No)
          +h8eq0 = Equal.trans(U32, r8, Bool.to_u32(El.Quan.binds(p, bq, ax)), 0, h8x,
            Equal.cong(Bool, U32, z => Bool.to_u32(z), El.Quan.binds(p, bq, ax), False{}, hf))
          +hg8f = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(8n), S0), Some{r8}, Some{0}, h8_0,
            Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, r8, 0, h8eq0))
          -Qn = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s2) : Cr.Cir.State -> Type}
          -CONTn = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Qn, Lg.No) : Cr.Cir.State -> Type}
          +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Lam{p, f}), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}), N, hn,
            Wk.wk.size_pos(Bk.Term.Lam{p, f}))
          +RSn = Wk.wk.RS(tc, ca, ce, n, 3, scL)
          +Sn = Wk.wk.with_regs(s, RSn)
          +hresn = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(Sn, 4n), Some{3}, Wk.wk.wr_reg(s, RSn, 4n)) :
              {I.Mb.is(_, 3) == True{} : Bool}; {==}) :
            {Wk.wk.Res(x, Sn, e, Con{ag, rest}, A.AW.none{}) == True{} : Bool}}
          q = Wk.wk.fin(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s, L, tc, ce, e, ca, Con{ag, rest}, scL, 3,
            hs, {==}, hL, hhw, hst, hfx, hout, houtn, hresn)
          tdone = Wk.wk.loop_done(funcs, s, RSn, b, Qn, 3, {==}, {==}, q)
          tset = Wk.wk.set_wr1(funcs, True{}, 4n, Mc.M.c(3), s, RS0, b, CONTn, 3, {==}, {==}, tdone)
          Wk.wk.tot_if_f(funcs, True{}, Mc.M.g(8n), Mc.M.do([
            Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
            Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
            Mc.M.set(2n, Mc.M.g(5n)),
            Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
            Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]),
            Mc.M.set(4n, Mc.M.c(3)), S0, b, CONTn, Lg.No, 0, hg8f, {==}, tset)))

def wc.lam_con(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +p: Bk.Quan, +f: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lam{p, f}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +bq: Bk.Quan, +bk: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +b5: U32, +b6: U32, +b7: U32, +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32,
  +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{bq, bk, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Lam{p, f})), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, [b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
      A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{A.Ag{bq, bk, ax}, rest}), s2), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{bq, bk, ax} : A.Ag}
      +scL = {[b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +w = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{ag, rest})
      -Q0 = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2) : Cr.Cir.State -> Type}
      -CONT = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q0, Lg.No) : Cr.Cir.State -> Type}
      +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
      +S0 = Wk.wk.with_regs(s, RS0)
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs_f, hs)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs_f, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs_f, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs_f, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +hca_qn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hca_kn = Wk.wk.chs_con_kn(x, stH, ag, rest, ca, hgo)
      +hca_held = Wk.wk.chs_con_held(x, stH, ag, rest, ca, hgo)
      +hca_cell = Wk.wk.chs_con_cell(x, stH, ag, rest, ca, hgo)
      +hnz = Wk.wk.chs_con_nz(x, stH, L, rs, fs, chs, ce, e, ca, ag, rest, hs)
      +hic = Wk.wk.hic(x, s, cregs, L, rs, fs, chs_f, tc, hs, himg)
      +hca1 = Wk.wk.wr_g(True{}, s, RS0, 1n)
      +heq0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(1n), Mc.M.c(0), S0, ca, 0, hca1, {==})
      +hevcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), S0),
        Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{0}, heq0,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), False{}, hnz))
      +hqn_eq = Wk.wk.u32_eq_ok(Hp.Qn(Lg.St.cells(s), tc), Mc.Img.quan(p),
        Wk.wk.chk_q(x, Lg.St.cells(s), tc, 0n, Bk.Term.Lam{p, f},
          Hp.view.chk(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), tc, 0n, Bk.Term.Lam{p, f},
            Wk.wk.v_is_some(Hp.V.at(x, s, tc, 0n), Bk.Term.Lam{p, f}, hat))))
      +qv = Mc.Img.quan(bq)
      +wx = Hp.Fd(2n, Lg.St.cells(s), ca)
      +RS1 = Wk.wk.RS(tc, ca, ce, n, 0, [ca, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16])
      +S1 = Wk.wk.with_regs(s, RS1)
      +h5_1 = Wk.wk.wr_g(True{}, s, RS1, 5n)
      +hq1_0 = Wk.wk.eval_q(True{}, Mc.M.g(5n), S1, ca, h5_1, hca_cell)
      +hq1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.q(Mc.M.g(5n)), S1),
        Some{Hp.Qn(Lg.St.cells(s), ca)}, Some{qv}, hq1_0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(s), ca), qv, hca_qn))
      +RS2 = Wk.wk.RS(tc, ca, ce, n, 0, [ca, b6, qv, b8, b9, b10, b11, b12, b13, b14, b15, b16])
      +S2 = Wk.wk.with_regs(s, RS2)
      +h5_2 = Wk.wk.wr_g(True{}, s, RS2, 5n)
      +hf2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(5n), S2, ca, h5_2, hca_cell)
      +RS3 = Wk.wk.RS(tc, ca, ce, n, 0, [ca, wx, qv, b8, b9, b10, b11, b12, b13, b14, b15, b16])
      +S3 = Wk.wk.with_regs(s, RS3)
      +h0_3 = Wk.wk.wr_g(True{}, s, RS3, 0n)
      +hq3_0 = Wk.wk.eval_q(True{}, Mc.M.g(0n), S3, tc, h0_3, hic)
      +hq3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.q(Mc.M.g(0n)), S3),
        Some{Hp.Qn(Lg.St.cells(s), tc)}, Some{Mc.Img.quan(p)}, hq3_0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(s), tc), Mc.Img.quan(p), hqn_eq))
      +hne1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.q(Mc.M.g(0n)), Mc.M.c(0), S3, Mc.Img.quan(p), 0, hq3, {==})
      +h7_3 = Wk.wk.wr_g(True{}, s, RS3, 7n)
      +hne2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(7n), Mc.M.c(0), S3, qv, 0, h7_3, {==})
      +heql0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{},
        Mc.M.ne(Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), S3,
        Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(qv, 0)), hne1, hne2)
      +heql = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(7n), Mc.M.c(0))), S3),
        Some{Bool.to_u32(U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(qv, 0))))},
        Some{Bool.to_u32(El.Quan.lives_as(p, bq))}, heql0,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)},
          U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(qv, 0))),
          El.Quan.lives_as(p, bq), wc.lam_lives_as(p, bq)))
      +w0 = Bool.to_u32(El.Quan.lives_as(p, bq))
      +RS4 = Wk.wk.RS(tc, ca, ce, n, 0, [ca, wx, qv, w0, b9, b10, b11, b12, b13, b14, b15, b16])
      +S4 = Wk.wk.with_regs(s, RS4)
      telse = Wk.wk.set_wr(funcs, True{}, 5n, Mc.M.g(1n),
        Mc.M.do([Mc.M.set(7n, Mc.M.q(Mc.M.g(5n))), Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(5n))),
          Mc.M.set(8n, Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)))),
          Mc.M.when(Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
            Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data()))),
          Mc.M.if(Mc.M.g(8n), Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
            Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
            Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]), Mc.M.set(4n, Mc.M.c(3)))]),
        s, RS0, b, CONT, ca, hca1, {==},
        Wk.wk.set_wr(funcs, True{}, 7n, Mc.M.q(Mc.M.g(5n)),
          Mc.M.do([Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(5n))),
            Mc.M.set(8n, Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)))),
            Mc.M.when(Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
              Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data()))),
            Mc.M.if(Mc.M.g(8n), Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
              Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
              Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]), Mc.M.set(4n, Mc.M.c(3)))]),
          s, RS1, b, CONT, qv, hq1, {==},
          Wk.wk.set_wr(funcs, True{}, 6n, Mc.M.f(2n, Mc.M.g(5n)),
            Mc.M.do([Mc.M.set(8n, Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)))),
              Mc.M.when(Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
                Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data()))),
              Mc.M.if(Mc.M.g(8n), Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]), Mc.M.set(4n, Mc.M.c(3)))]),
            s, RS2, b, CONT, wx, hf2, {==},
            Wk.wk.set_wr(funcs, True{}, 8n,
              Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.ne(Mc.M.g(7n), Mc.M.c(0))),
              Mc.M.do([Mc.M.when(Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
                  Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data()))),
                Mc.M.if(Mc.M.g(8n), Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                  Mc.M.set(2n, Mc.M.g(5n)), Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                  Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]), Mc.M.set(4n, Mc.M.c(3)))]),
              s, RS3, b, CONT, w0, heql, {==}, (
              +h8_4 = Wk.wk.wr_g(True{}, s, RS4, 8n)
              +h0_4 = Wk.wk.wr_g(True{}, s, RS4, 0n)
              +hq4_0 = Wk.wk.eval_q(True{}, Mc.M.g(0n), S4, tc, h0_4, hic)
              +hq4 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.q(Mc.M.g(0n)), S4),
                Some{Hp.Qn(Lg.St.cells(s), tc)}, Some{Mc.Img.quan(p)}, hq4_0,
                Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(s), tc), Mc.Img.quan(p), hqn_eq))
              +heq2_4 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.q(Mc.M.g(0n)), Mc.M.c(2), S4,
                Mc.Img.quan(p), 2, hq4, {==})
              +hcond4 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.g(8n),
                Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2)), S4, w0,
                Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)), h8_4, heq2_4)
              +cond_v = U32.and(w0, Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)))
              -Qmid = {sx => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.if(Mc.M.g(8n), Mc.M.do([
                  Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
                  Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                  Mc.M.set(2n, Mc.M.g(5n)),
                  Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                  Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]), Mc.M.set(4n, Mc.M.c(3)))]),
                sx, b, CONT, Lg.No) : Cr.Cir.State -> Type}
              +if_stmt = Mc.M.if(Mc.M.g(8n), Mc.M.do([
                Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
                Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
                Mc.M.set(2n, Mc.M.g(5n)),
                Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
                Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]), Mc.M.set(4n, Mc.M.c(3)))
              hwx_info = Wk.wk.chs_con_wx_info(x, stH, L, rs, fs, chs, ce, e, ca, bq, bk, ax, rest, hs)
              +hwx_cell = wc.wx_cell(stH, L, x, ca, ax, hwx_info)
              +h6_4 = Wk.wk.wr_g(True{}, s, RS4, 6n)
              +hflag4 = Wk.wk.eval_flag(True{}, Mc.M.g(6n), Mc.F.data(), S4, wx, h6_4, hwx_cell)
              +dv = Bool.to_u32(Hp.Fl(Lg.St.cells(s), wx, Mc.F.data()))
              +hheld_l = K.bool.and_l(Hp.V.is(Hp.V.at(x, s, wx, 0n), ax),
                Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), wx, 0n), hca_held)
              +hchk_wx = Hp.view.chk(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), wx, 0n, ax,
                Wk.wk.v_is_some(Hp.V.at(x, s, wx, 0n), ax, hheld_l))
              +hdata_wx = Wk.wk.chk_data(x, Lg.St.cells(s), wx, 0n, ax, hchk_wx)
              +hdv = Equal.cong(Bool, U32, z => Bool.to_u32(z), Hp.Fl(Lg.St.cells(s), wx, Mc.F.data()),
                El.Term.is_data(ax), hdata_wx)
              twhen = K.bool.case(U32.is_zero(cond_v),
                Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lam{p, f}) ->
                Lg.Tot.go(funcs, True{},
                  Mc.M.if(Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
                    Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data())), Cr.Cir.Stmt.nop{}),
                  S4, b, Qmid, Lg.No),
                hz => ih1 => (
                  +hbind_f = Equal.cong(Bool, U32, z => Bool.to_u32(z), El.Quan.lives_as(p, bq),
                    El.Quan.binds(p, bq, ax), wc.lam_binds_when_f(p, bq, ax, hz))
                  tif_f = wc.lam_if(extra, x, cregs, rs, fs, chs, st0, N, p, f, ih1, s, L, tc, ce, e, ca,
                    bq, bk, ax, rest, ca, wx, qv, w0, b9, b10, b11, b12, b13, b14, b15, b16,
                    hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, {==}, hbind_f)
                  qmid_f = wc.tot_nop_after(funcs, True{}, if_stmt, S4, b, CONT, tif_f)
                  tnop = Wk.wk.tot_nop(funcs, True{}, S4, b, Qmid, Lg.No, qmid_f)
                  Wk.wk.tot_if_f(funcs, True{},
                    Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
                    Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data())), Cr.Cir.Stmt.nop{},
                    S4, b, Qmid, Lg.No, cond_v, hcond4, hz, tnop)),
                hnz => ih2 => (
                  +hbind_dv = Equal.trans(U32, dv, Bool.to_u32(El.Term.is_data(ax)), Bool.to_u32(El.Quan.binds(p, bq, ax)),
                    hdv, Equal.cong(Bool, U32, z => Bool.to_u32(z), El.Term.is_data(ax), El.Quan.binds(p, bq, ax),
                      wc.lam_binds_when_t(p, bq, ax, hnz)))
                  +RS4d = Wk.wk.RS(tc, ca, ce, n, 0, [ca, wx, qv, dv, b9, b10, b11, b12, b13, b14, b15, b16])
                  +S4d = Wk.wk.with_regs(s, RS4d)
                  tif_d = wc.lam_if(extra, x, cregs, rs, fs, chs, st0, N, p, f, ih2, s, L, tc, ce, e, ca,
                    bq, bk, ax, rest, ca, wx, qv, dv, b9, b10, b11, b12, b13, b14, b15, b16,
                    hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, {==}, hbind_dv)
                  qmid_d = wc.tot_nop_after(funcs, True{}, if_stmt, S4d, b, CONT, tif_d)
                  tset8 = Wk.wk.set_wr1(funcs, True{}, 8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data()),
                    s, RS4, b, Qmid, dv, hflag4, {==}, qmid_d)
                  Wk.wk.tot_if_t(funcs, True{},
                    Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
                    Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data())), Cr.Cir.Stmt.nop{},
                    S4, b, Qmid, Lg.No, cond_v, hcond4, hnz, tset8)))(ih)
              Lg.tot.seq.go(funcs, True{},
                Mc.M.if(Mc.M.and(Mc.M.g(8n), Mc.M.eq(Mc.M.q(Mc.M.g(0n)), Mc.M.c(2))),
                  Mc.M.set(8n, Mc.M.flag(Mc.M.g(6n), Mc.F.data())), Cr.Cir.Stmt.nop{}),
                Mc.M.do([if_stmt]), S4, b, CONT, Lg.No, twhen))))))
      +etg = Wk.wk.tag_of(x, s, tc, Bk.Term.Lam{p, f}, 7, {==}, hat, {==})
      tif = Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(2)), wc.lam_else(),
        S0, b, CONT, Lg.No, 0, hevcond, {==}, telse)
      Wk.wk.loop_step(funcs, s, RS0, b, Q0, tc, 7, {==}, {==}, hic, etg,
        (%Equal.sym(Cr.Cir.Stmt, Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(7, 7), 0n)),
          Mc.Fn.walk.lam(), {==}) :
          Lg.Tot.go(funcs, True{}, _, S0, b, CONT, Lg.No);
         tif))
def wc.lam_case(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +p: Bk.Quan, +f: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lam{p, f}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  ys: List<&2, A.Ag>, +sc: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Lam{p, f})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, sc)),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, ys), s2), Lg.No):
  match ys:
    case Nil{}:
      Wk.wk.sc12(sc,
        s => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
          Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, s)),
          I.Cells.bytes(Hp.Cx.fi(x), N),
          s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, []), s2), Lg.No),
        hsc,
        b5 => b6 => b7 => b8 => b9 => b10 => b11 => b12 => b13 => b14 => b15 => b16 => (
          +scL = {[b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
          +n = List.length(&2, A.Ag, e)
          +funcs = R.Funcs(extra)
          +b = I.Cells.bytes(Hp.Cx.fi(x), N)
          +w = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, [])
          -Q0 = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2) : Cr.Cir.State -> Type}
          -CONT = {s => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s, b, Q0, Lg.No) : Cr.Cir.State -> Type}
          +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
          +RS1 = Wk.wk.RS(tc, ca, ce, n, 2, scL)
          +S0 = Wk.wk.with_regs(M, RS0)
          +S1 = Wk.wk.with_regs(M, RS1)
          +hz = Wk.wk.chs_nil_zero(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs, ce, e, ca, hs)
          +hca = Wk.wk.wr_g(True{}, M, RS0, 1n)
          +heq0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(1n), Mc.M.c(0), S0, ca, 0, hca, {==})
          +hevcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), S0),
            Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{1}, heq0,
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), True{}, hz))
          +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Lam{p, f}), Wk.wk.pot([]), N, hn,
            Wk.wk.size_pos(Bk.Term.Lam{p, f}))
          +hres = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(S1, 4n), Some{2}, Wk.wk.wr_reg(M, RS1, 4n)) :
              {I.Mb.is(_, 2) && U32.is_zero(Lg.St.reg(S1, 1n)) == True{} : Bool};
            %Equal.sym(U32, Lg.St.reg(S1, 1n), ca, Wk.wk.wr_sreg(M, RS1, 1n)) :
              {I.Mb.is(Some{2}, 2) && U32.is_zero(_) == True{} : Bool};
            hz) : {Wk.wk.Res(x, S1, e, [], A.AW.waits{}) == True{} : Bool}}
          q = Wk.wk.fin(x, cregs, rs, fs, chs, st0, N, A.AW.waits{}, M, L, tc, ce, e, ca, [], scL, 2,
            hs, {==}, hL, hhw, hst, hfx, hout, houtn, hres)
          tdone = Wk.wk.loop_done(funcs, M, RS1, b, Q0, 2, {==}, {==}, q)
          tset = Wk.wk.set_wr1(funcs, True{}, 4n, Mc.M.c(2), M, RS0, b, CONT, 2, {==}, {==}, tdone)
          +etg = Wk.wk.tag_of(x, M, tc, Bk.Term.Lam{p, f}, 7, {==}, hat, {==})
          +hic = Wk.wk.hic(x, M, cregs, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, tc, hs, himg)
          tif = Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(2)), wc.lam_else(),
            S0, b, CONT, Lg.No, 1, hevcond, {==}, tset)
          Wk.wk.loop_step(funcs, M, RS0, b, Q0, tc, 7, {==}, {==}, hic, etg,
            (%Equal.sym(Cr.Cir.Stmt, Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(7, 7), 0n)),
              Mc.Fn.walk.lam(), {==}) :
              Lg.Tot.go(funcs, True{}, _, S0, b, CONT, Lg.No);
             tif))))
    case Con{A.Ag{+q, +k, +ax}, +rest}:
      Wk.wk.sc12(sc,
        s => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
          Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, s)),
          I.Cells.bytes(Hp.Cx.fi(x), N),
          s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
            A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, Con{A.Ag{q, k, ax}, rest}), s2), Lg.No),
        hsc,
        b5 => b6 => b7 => b8 => b9 => b10 => b11 => b12 => b13 => b14 => b15 => b16 =>
          wc.lam_con(extra, x, cregs, rs, fs, chs, st0, N, p, f, ih, M, L, tc, ce, e, ca,
            q, k, ax, rest, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
            hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn))

def wc.walk_lam(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +p: Bk.Quan, +f: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lam{p, f})) ->
  Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Lam{p, f}):
  M => L => tc => ce => e => ca => ys => sc => hs => hsc => himg => hat => hwin => hn => hhw => hst => hfx => hout => houtn =>
    wc.lam_case(extra, x, cregs, rs, fs, chs, st0, N, p, f, ih, M, L, tc, ce, e, ca, ys, sc,
      hs, hsc, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn)



def wc.mat_aux_h(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  p: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
     (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
      ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})))) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool}):
  match p:
    case Tuple{_, q}:
      match q:
        case Tuple{rh, _}:
          rh

def wc.mat_aux_m(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  p: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
     (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
      ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})))) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool}):
  match p:
    case Tuple{_, q}:
      match q:
        case Tuple{_, rm}:
          rm

def wc.mat_aux_p(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  p: {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
     (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
      ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})))) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool}:
  match p:
    case Tuple{hp, _}:
      hp

def wc.case_lab(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, ax: Bk.Term, +rest: List<&2, A.Ag>, R: Type,
  on_lab: @+j: List<&2, Word(8n)> -> @+eq: {ax == Bk.Term.Lab{j} : Bk.Term} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e, Con{A.Ag{q, kn, ax}, rest}) ==
      A.AM.walk.if(El.Quan.live(q), A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(ds, h, e, rest), A.AM.walk(ds, m, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}))) : A.AW} -> R,
  on_other: @+hnt: {U32.is_eq(Hp.V.tag(ax), Mc.T.lab()) == False{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e, Con{A.Ag{q, kn, ax}, rest}) == A.AW.none{} : A.AW} -> R) -> R:
  match ax:
    case Bk.Term.Lab{+j}:
      on_lab(j, {==}, {==})
    case Bk.Term.Var{_}:
      on_other({==}, {==})
    case Bk.Term.Ref{_}:
      on_other({==}, {==})
    case Bk.Term.Ann{_, _}:
      on_other({==}, {==})
    case Bk.Term.Let{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Typ{_}:
      on_other({==}, {==})
    case Bk.Term.Min{_, _}:
      on_other({==}, {==})
    case Bk.Term.All{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Lam{_, _}:
      on_other({==}, {==})
    case Bk.Term.App{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Sig{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Tup{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Prj{_}:
      on_other({==}, {==})
    case Bk.Term.Enu{_}:
      on_other({==}, {==})
    case Bk.Term.Mat{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Efq{}:
      on_other({==}, {==})
    case Bk.Term.Eql{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Rfl{}:
      on_other({==}, {==})
    case Bk.Term.Rwt{_, _, _}:
      on_other({==}, {==})

def wc.mat_none_step(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ys: List<&2, A.Ag>,
  +sc: List<&2, U32>, +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +hL: {Nat.is_le(List.length(&2, U32, L), N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.set(4n, Mc.M.c(3)),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, sc)),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s3), Lg.No), Lg.No):
  +n = List.length(&2, A.Ag, e)
  +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, sc)
  +RSn = Wk.wk.RS(tc, ca, ce, n, 3, sc)
  +Sn = Wk.wk.with_regs(M, RSn)
  -Qn = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s2) : Cr.Cir.State -> Type}
  -CONTn = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N), Qn, Lg.No) : Cr.Cir.State -> Type}
  +hresn = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(Sn, 4n), Some{3}, Wk.wk.wr_reg(M, RSn, 4n)) :
      {I.Mb.is(_, 3) == True{} : Bool}; {==}) :
    {Wk.wk.Res(x, Sn, e, ys, A.AW.none{}) == True{} : Bool}}
  q = Wk.wk.fin(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, M, L, tc, ce, e, ca, ys, sc, 3,
    hs, hsc, hL, hhw, hst, hfx, hout, houtn, hresn)
  tdone = Wk.wk.loop_done(funcs, M, RSn, I.Cells.bytes(Hp.Cx.fi(x), N), Qn, 3, {==}, {==}, q)
  Wk.wk.set_wr1(funcs, True{}, 4n, Mc.M.c(3), M, RS0, I.Cells.bytes(Hp.Cx.fi(x), N), CONTn, 3, {==}, {==}, tdone)

def wc.tg_ne_lab(+m: U32, +v: U32, +htg: {Hp.V.tag.of(m) == v : U32},
  +hne: {U32.is_eq(v, Mc.T.lab()) == False{} : Bool}) ->
  {U32.is_eq(m, Mc.T.lab()) == False{} : Bool}:
  K.bool.case(U32.is_le(19, m) && U32.is_le(m, 22),
    {U32.is_eq(m, Mc.T.lab()) == False{} : Bool},
    ht => (
      +h19 = K.bool.and_l(U32.is_le(19, m), U32.is_le(m, 22), ht)
      K.bool.case(U32.is_eq(m, Mc.T.lab()), {U32.is_eq(m, Mc.T.lab()) == False{} : Bool},
        hm => (
          +em = Wk.wk.u32_eq_ok(m, Mc.T.lab(), hm)
          +enm = Equal.cong(U32, Nat, z => U32.to_nat(z), m, Mc.T.lab(), em)
          +hle = Z.le.of(19, m, h19)
          +hle13 = N.le_rw_r(19n, U32.to_nat(m), 13n, enm, hle)
          +h14 = N.le_trans(14n, 19n, 13n, N.toLe(14n, 19n, {==}), hle13)
          Empty.absurd({U32.is_eq(m, Mc.T.lab()) == False{} : Bool}, N.not_succ_le(13n, h14))),
        hf => hf)),
    hf => (
      +etm = Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, m),
        U32.is_le(19, m) && U32.is_le(m, 22), False{}, hf)
      +emv = Equal.trans(U32, m, Hp.V.tag.of(m), v, Equal.sym(U32, Hp.V.tag.of(m), m, etm), htg)
      Equal.trans(Bool, U32.is_eq(m, Mc.T.lab()), U32.is_eq(v, Mc.T.lab()), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.lab()), m, v, emv), hne)))

def wc.mat_else() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(5n, Mc.M.g(1n)),
    Mc.M.set(7n, Mc.M.q(Mc.M.g(5n))),
    Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(5n))),
    Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab()))),
      Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(6n)), Mc.M.f(2n, Mc.M.g(0n))), Mc.M.do([
        Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
        Mc.M.dec(6n),
        Mc.M.release(5n),
        Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(0n))))]),
        Mc.M.set(0n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(0n))))),
      Mc.M.set(4n, Mc.M.c(3)))])

def wc.quan_live_ne(q: Bk.Quan) -> {U32.is_ne(Mc.Img.quan(q), 0) == El.Quan.live(q) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def wc.u32_and_zero_r(b: Bool) -> {U32.and(Bool.to_u32(b), 0) == 0 : U32}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def wc.mat_hn(+a: Nat, +sh: Nat, +sm: Nat, +p: Nat, +q: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, 1n+Nat.add(sh, sm)), q)), 2n+n) == True{} : Bool},
  +hp: {Nat.is_le(p, 2n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, sm), p)), 2n+n) == True{} : Bool}:
  +ms = Nat.mul(2n, sm)
  +mh = Nat.mul(2n, 1n+Nat.add(sh, sm))
  +hA = Wk.wk.nat_add_le_r(ms, p, 2n, N.toT(Nat.is_le(p, 2n), hp))
  +hs_le = N.le_rw_r(sm, Nat.add(sm, sh), Nat.add(sh, sm), Wk.wk.nat_add_comm(sm, sh), N.le_add_r(sm, sh))
  +hB = Wk.wk.nat_mul_le_r(2n, sm, Nat.add(sh, sm), hs_le)
  +hC = N.add_mono(ms, Nat.mul(2n, Nat.add(sh, sm)), 2n, 2n, hB, N.le_refl(2n))
  +eC = Equal.trans(Nat, Nat.add(Nat.mul(2n, Nat.add(sh, sm)), 2n), 2n+Nat.mul(2n, Nat.add(sh, sm)), mh,
    Wk.wk.nat_add_comm(Nat.mul(2n, Nat.add(sh, sm)), 2n),
    Equal.sym(Nat, mh, 2n+Nat.mul(2n, Nat.add(sh, sm)), Wk.wk.nat_mul2_add(1n, Nat.add(sh, sm))))
  +hD = N.le_rw_r(Nat.add(ms, 2n), Nat.add(Nat.mul(2n, Nat.add(sh, sm)), 2n), mh, eC, hC)
  +hE = N.le_trans(Nat.add(ms, p), Nat.add(ms, 2n), mh, hA, hD)
  +hF = Wk.wk.nat_add_le_r(a, Nat.add(ms, p), mh, hE)
  +hG = N.le_add_r(mh, q)
  +hH = Wk.wk.nat_add_le_r(a, mh, Nat.add(mh, q), hG)
  +hI = N.le_trans(Nat.add(a, Nat.add(ms, p)), Nat.add(a, mh), Nat.add(a, Nat.add(mh, q)), hF, hH)
  +hJ = N.le_trans(Nat.add(a, Nat.add(ms, p)), Nat.add(a, Nat.add(mh, q)), 2n+n, hI,
    N.toLe(Nat.add(a, Nat.add(mh, q)), 2n+n, hn))
  Wk.wk.fromT(Nat.is_le(Nat.add(a, Nat.add(ms, p)), 2n+n), hJ)

def wc.mat_hn_h(+a: Nat, +sh: Nat, +sm: Nat, +p: Nat, +q: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, 1n+Nat.add(sh, sm)), q)), 2n+n) == True{} : Bool},
  +hp: {Nat.is_le(p, 2n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, sh), p)), 2n+n) == True{} : Bool}:
  +ms = Nat.mul(2n, sh)
  +mh = Nat.mul(2n, 1n+Nat.add(sh, sm))
  +hA = Wk.wk.nat_add_le_r(ms, p, 2n, N.toT(Nat.is_le(p, 2n), hp))
  +hB = Wk.wk.nat_mul_le_r(2n, sh, Nat.add(sh, sm), N.le_add_r(sh, sm))
  +hC = N.add_mono(ms, Nat.mul(2n, Nat.add(sh, sm)), 2n, 2n, hB, N.le_refl(2n))
  +eC = Equal.trans(Nat, Nat.add(Nat.mul(2n, Nat.add(sh, sm)), 2n), 2n+Nat.mul(2n, Nat.add(sh, sm)), mh,
    Wk.wk.nat_add_comm(Nat.mul(2n, Nat.add(sh, sm)), 2n),
    Equal.sym(Nat, mh, 2n+Nat.mul(2n, Nat.add(sh, sm)), Wk.wk.nat_mul2_add(1n, Nat.add(sh, sm))))
  +hD = N.le_rw_r(Nat.add(ms, 2n), Nat.add(Nat.mul(2n, Nat.add(sh, sm)), 2n), mh, eC, hC)
  +hE = N.le_trans(Nat.add(ms, p), Nat.add(ms, 2n), mh, hA, hD)
  +hF = Wk.wk.nat_add_le_r(a, Nat.add(ms, p), mh, hE)
  +hG = N.le_add_r(mh, q)
  +hH = Wk.wk.nat_add_le_r(a, mh, Nat.add(mh, q), hG)
  +hI = N.le_trans(Nat.add(a, Nat.add(ms, p)), Nat.add(a, mh), Nat.add(a, Nat.add(mh, q)), hF, hH)
  +hJ = N.le_trans(Nat.add(a, Nat.add(ms, p)), Nat.add(a, Nat.add(mh, q)), 2n+n, hI,
    N.toLe(Nat.add(a, Nat.add(mh, q)), 2n+n, hn))
  Wk.wk.fromT(Nat.is_le(Nat.add(a, Nat.add(ms, p)), 2n+n), hJ)

def wc.tot_coerce_stmt(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +e: {s1 == s2 : Cr.Cir.Stmt}, t: Lg.Tot.go(funcs, in_func, s1, st, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, s2, st, b, Q, H):
  %e : Lg.Tot.go(funcs, in_func, _, st, b, Q, H)
  t

def wc.tot_coerce_state(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt,
  +st1: Cr.Cir.State, +st2: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +e: {st1 == st2 : Cr.Cir.State}, t: Lg.Tot.go(funcs, in_func, s, st2, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, s, st1, b, Q, H):
  %Equal.sym(Cr.Cir.State, st1, st2, e) : Lg.Tot.go(funcs, in_func, s, _, b, Q, H)
  t

def wc.then_assoc(o: Cr.Cir.Out, -k1: Cr.Cir.State -> Cr.Cir.Out, -k2: Cr.Cir.State -> Cr.Cir.Out) ->
  {Cr.Cir.exec.then(Cr.Cir.exec.then(o, k1), k2) == Cr.Cir.exec.then(o, t => Cr.Cir.exec.then(k1(t), k2)) : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def wc.exec_seq_assoc(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(fuel, funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.seq{a, b}, c}, st) ==
    Cr.Cir.exec.go(fuel, funcs, in_func, Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.seq{b, c}}, st) : Cr.Cir.Out}:
  match fuel:
    case 0n:
      wc.then_assoc(Cr.Cir.exec.go(0n, funcs, in_func, a, st),
        t => Cr.Cir.exec.go(0n, funcs, in_func, b, t),
        t => Cr.Cir.exec.go(0n, funcs, in_func, c, t))
    case 1n+p:
      wc.then_assoc(Cr.Cir.exec.go(1n+p, funcs, in_func, a, st),
        t => Cr.Cir.exec.go(1n+p, funcs, in_func, b, t),
        t => Cr.Cir.exec.go(1n+p, funcs, in_func, c, t))

def wc.tot_reassoc(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +b: Cr.Cir.Stmt, +c: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.seq{a, b}, c}, st, bud, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.seq{b, c}}, st, bud, Q, Lg.No):
  match t:
    case Tuple{+f, hok}:
      +e = wc.exec_seq_assoc(f, funcs, in_func, a, b, c, st)
      (f, {(%e :
        Lg.Ok(_, Lg.Lim(st), bud, Q, Lg.No); hok) :
        Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.seq{b, c}}, st), Lg.Lim(st), bud, Q, Lg.No)})

def wc.mat_miss(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +bq: Bk.Quan, +bk: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32,
  +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{bq, bk, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Mat{k0, h, m})), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  h_m: {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), tc))) == True{} : Bool} &
       ({Hp.V.is(Hp.V.at(x, M, Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), tc)), 0n), m) == True{} : Bool} &
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), tc))), x) == True{} : Bool}),
  +hi_p: {Hp.V.img(x, Lg.St.cells(M), Hp.Fd(3n, Lg.St.cells(M), tc)) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.set(0n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(0n)))),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, [r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), m, e, Con{A.Ag{bq, bk, ax}, rest}), s3), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{bq, bk, ax} : A.Ag}
      +scL = {[r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] : List<&2, U32>}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wm = A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest})
      -Qm = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, wm, s2) : Cr.Cir.State -> Type}
      -CONTm = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Qm, Lg.No) : Cr.Cir.State -> Type}
      +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
      +S0 = Wk.wk.with_regs(s, RS0)
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      +hfix = Wk.wk.h_fix(x, stH, L, rs, fs, chs_f, hs)
      +hic = Wk.wk.hic(x, s, cregs, L, rs, fs, chs_f, tc, hs, himg)
      +p = Hp.Fd(3n, Lg.St.cells(s), tc)
      +tc_m = Hp.Fd(3n, Lg.St.cells(s), p)
      +hic_p = Wk.wk.fix_is_cell_img(x, stH, p, hfix, hi_p)
      +h0 = Wk.wk.wr_g(True{}, s, RS0, 0n)
      +hf1 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(0n), S0, tc, h0, hic)
      +hf2 = Wk.wk.eval_field(True{}, 3n, Mc.M.f(3n, Mc.M.g(0n)), S0, p, hf1, hic_p)
      +hlt = Wk.wk.nat_lt_of_le_succ(Pg.Term.size(m), 1n+Nat.add(Pg.Term.size(h), Pg.Term.size(m)),
        N.add_mono(1n, 1n, Pg.Term.size(m), Nat.add(Pg.Term.size(h), Pg.Term.size(m)),
          N.le_refl(1n),
          N.le_rw_r(Pg.Term.size(m), Nat.add(Pg.Term.size(m), Pg.Term.size(h)), Nat.add(Pg.Term.size(h), Pg.Term.size(m)),
            Wk.wk.nat_add_comm(Pg.Term.size(m), Pg.Term.size(h)), N.le_add_r(Pg.Term.size(m), Pg.Term.size(h)))))
      +hnm = wc.mat_hn(List.length(&2, U32, L), Pg.Term.size(h), Pg.Term.size(m),
        Wk.wk.pot(Con{ag, rest}), Wk.wk.pot(Con{ag, rest}), N, hn,
        Wk.wk.pot_le2(Con{ag, rest}))
      Wk.wk.set_wr1(funcs, True{}, 0n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(0n))), s, RS0, b, CONTm, tc_m, hf2, {==},
        Wk.wk.pair_t_elim({Hp.V.img(x, Lg.St.cells(s), tc_m) == True{} : Bool},
          {Hp.V.is(Hp.V.at(x, s, tc_m, 0n), m) == True{} : Bool} &
          {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), tc_m), x) == True{} : Bool},
          Lg.Tot.go(funcs, True{}, Wk.wk.floop(), Wk.wk.with_regs(s, List.set(&2, U32, RS0, 0n, tc_m)), b, Qm, Lg.No),
          h_m, himg_m => pbc =>
            Wk.wk.pair_t_elim({Hp.V.is(Hp.V.at(x, s, tc_m, 0n), m) == True{} : Bool},
              {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), tc_m), x) == True{} : Bool},
              Lg.Tot.go(funcs, True{}, Wk.wk.floop(), Wk.wk.with_regs(s, List.set(&2, U32, RS0, 0n, tc_m)), b, Qm, Lg.No),
              pbc, hat_m => hwin_m =>
                ih(m, hlt, s, L, tc_m, ce, e, ca, Con{ag, rest}, scL, hs, {==},
                  himg_m, hat_m, hwin_m, hnm, hhw, hst, hfx, hout, houtn))))

def wc.mat_nonlab(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +bq: Bk.Quan, +bk: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32,
  +r13: U32, +r14: U32, +r15: U32, +r16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{bq, bk, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Mat{k0, h, m})), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +h6x: {r6 == Hp.Fd(2n, Lg.St.cells(M), ca) : U32},
  +hnt: {U32.is_eq(Hp.V.tag(ax), Mc.T.lab()) == False{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, Con{A.Ag{bq, bk, ax}, rest}) == A.AW.none{} : A.AW}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab()))),
      Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(6n)), Mc.M.f(2n, Mc.M.g(0n))),
        Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.dec(6n), Mc.M.release(5n),
          Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(0n))))]),
        Mc.M.set(0n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(0n))))),
      Mc.M.set(4n, Mc.M.c(3))),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, [r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, Con{A.Ag{bq, bk, ax}, rest}), s3), Lg.No), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{bq, bk, ax} : A.Ag}
      +scL = {[r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] : List<&2, U32>}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +wroot = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, Con{ag, rest})
      +RS3 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
      +S3 = Wk.wk.with_regs(s, RS3)
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs_f, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs_f, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs_f, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +hca_held = Wk.wk.chs_con_held(x, stH, ag, rest, ca, hgo)
      hwx_info = Wk.wk.chs_con_wx_info(x, stH, L, rs, fs, chs, ce, e, ca, bq, bk, ax, rest, hs)
      +hwx_cell = wc.wx_cell(stH, L, x, ca, ax, hwx_info)
      +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Mat{k0, h, m}), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}), N, hn,
        Wk.wk.size_pos(Bk.Term.Mat{k0, h, m}))
      +wx = Hp.Fd(2n, Lg.St.cells(s), ca)
      +h7 = Wk.wk.wr_g(True{}, s, RS3, 7n)
      +hne = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(7n), Mc.M.c(0), S3, r7, 0, h7, {==})
      +h6 = Wk.wk.wr_g(True{}, s, RS3, 6n)
      +h6wx = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(6n), S3), Some{r6}, Some{wx}, h6,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, r6, wx, h6x))
      +htag = Wk.wk.eval_tag(True{}, Mc.M.g(6n), S3, wx, h6wx, hwx_cell)
      +hheld_l = K.bool.and_l(Hp.V.is(Hp.V.at(x, s, wx, 0n), ax),
        Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), wx, 0n), hca_held)
      +htg_wx = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), wx, 0n, ax,
        Wk.wk.v_is_some(Hp.V.at(x, s, wx, 0n), ax, hheld_l))
      +hne_tag = wc.tg_ne_lab(Hp.Tg(Lg.St.cells(s), wx), Hp.V.tag(ax), htg_wx, hnt)
      +heq_tag0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab()), S3,
        Hp.Tg(Lg.St.cells(s), wx), Mc.T.lab(), htag, {==})
      +heq_tag = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab())), S3),
        Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(s), wx), Mc.T.lab()))}, Some{0}, heq_tag0,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(Hp.Tg(Lg.St.cells(s), wx), Mc.T.lab()), False{}, hne_tag))
      +hand0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)),
        Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab())), S3,
        Bool.to_u32(U32.is_ne(r7, 0)), 0, hne, heq_tag)
      +hcond0 = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab()))), S3),
        Some{U32.and(Bool.to_u32(U32.is_ne(r7, 0)), 0)}, Some{0}, hand0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(U32.is_ne(r7, 0)), 0), 0, wc.u32_and_zero_r(U32.is_ne(r7, 0))))
      -Qn = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s2) : Cr.Cir.State -> Type}
      -CONTn = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Qn, Lg.No) : Cr.Cir.State -> Type}
      +mat_if = Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(6n)), Mc.M.f(2n, Mc.M.g(0n))),
          Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.dec(6n), Mc.M.release(5n),
            Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(0n))))]),
          Mc.M.set(0n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(0n))))),
        Mc.M.set(4n, Mc.M.c(3)))
      tsetn = wc.mat_none_step(funcs, x, cregs, rs, fs, chs, st0, N, s, L, tc, ce, e, ca, Con{ag, rest}, scL, {==},
        hs, hL, hhw, hst, hfx, hout, houtn)
      tif = Wk.wk.tot_if_f(funcs, True{},
        Mc.M.and(Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(6n)), Mc.M.f(2n, Mc.M.g(0n))),
          Mc.M.do([Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))), Mc.M.dec(6n), Mc.M.release(5n),
            Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(0n))))]),
          Mc.M.set(0n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(0n))))),
        Mc.M.set(4n, Mc.M.c(3)), S3, b, CONTn, Lg.No, 0, hcond0, {==}, tsetn)
      %Equal.sym(A.AW, wroot, A.AW.none{}, ew) :
        Lg.Tot.go(funcs, True{}, mat_if, S3, b,
          s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
            s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No)
      tif

def wc.mat_con(dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +bq: Bk.Quan, +bk: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +b5: U32, +b6: U32, +b7: U32, +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32,
  +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{bq, bk, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Mat{k0, h, m})), Wk.wk.pot(Con{A.Ag{bq, bk, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, [b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
      A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, Con{A.Ag{bq, bk, ax}, rest}), s2), Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ag = {A.Ag{bq, bk, ax} : A.Ag}
      +scL = {[b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +n = List.length(&2, A.Ag, e)
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +w = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, Con{ag, rest})
      -Q0 = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2) : Cr.Cir.State -> Type}
      -CONT = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q0, Lg.No) : Cr.Cir.State -> Type}
      +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
      +S0 = Wk.wk.with_regs(s, RS0)
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +stH = Wk.wk.with_regs(s, cregs)
      +hchs = Wk.wk.h_chs(x, stH, L, rs, fs, chs_f, hs)
      +hall = K.bool.and_l(Hp.Chs.all(chs_f, x, stH), Hp.V.nodup(Hp.Chs.nodes(chs_f, Lg.St.cells(stH))), hchs)
      +hall2 = K.bool.and_r(Hp.Chs.go(e, x, stH, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, stH), hall)
      +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, stH, ca), Hp.Chs.all(chs, x, stH), hall2)
      +hca_qn = Wk.wk.chs_con_qn(x, stH, ag, rest, ca, hgo)
      +hca_cell = Wk.wk.chs_con_cell(x, stH, ag, rest, ca, hgo)
      +hnz = Wk.wk.chs_con_nz(x, stH, L, rs, fs, chs, ce, e, ca, ag, rest, hs)
      +hic = Wk.wk.hic(x, s, cregs, L, rs, fs, chs_f, tc, hs, himg)
      +hca1 = Wk.wk.wr_g(True{}, s, RS0, 1n)
      +heq0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(1n), Mc.M.c(0), S0, ca, 0, hca1, {==})
      +hevcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), S0),
        Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{0}, heq0,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), False{}, hnz))
      +qv = Mc.Img.quan(bq)
      +wx = Hp.Fd(2n, Lg.St.cells(s), ca)
      +RS1 = Wk.wk.RS(tc, ca, ce, n, 0, [ca, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16])
      +S1 = Wk.wk.with_regs(s, RS1)
      +h5_1 = Wk.wk.wr_g(True{}, s, RS1, 5n)
      +hq1_0 = Wk.wk.eval_q(True{}, Mc.M.g(5n), S1, ca, h5_1, hca_cell)
      +hq1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.q(Mc.M.g(5n)), S1),
        Some{Hp.Qn(Lg.St.cells(s), ca)}, Some{qv}, hq1_0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(s), ca), qv, hca_qn))
      +RS2 = Wk.wk.RS(tc, ca, ce, n, 0, [ca, b6, qv, b8, b9, b10, b11, b12, b13, b14, b15, b16])
      +S2 = Wk.wk.with_regs(s, RS2)
      +h5_2 = Wk.wk.wr_g(True{}, s, RS2, 5n)
      +hf2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(5n), S2, ca, h5_2, hca_cell)
      +RS3 = Wk.wk.RS(tc, ca, ce, n, 0, [ca, wx, qv, b8, b9, b10, b11, b12, b13, b14, b15, b16])
      +S3 = Wk.wk.with_regs(s, RS3)
      +mat_if = Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(6n)), Mc.M.f(2n, Mc.M.g(0n))), Mc.M.do([
          Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
          Mc.M.dec(6n),
          Mc.M.release(5n),
          Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(0n))))]),
          Mc.M.set(0n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(0n))))),
        Mc.M.set(4n, Mc.M.c(3)))
      telse = Wk.wk.set_wr(funcs, True{}, 5n, Mc.M.g(1n),
        Mc.M.do([Mc.M.set(7n, Mc.M.q(Mc.M.g(5n))), Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(5n))), mat_if]),
        s, RS0, b, CONT, ca, hca1, {==},
        Wk.wk.set_wr(funcs, True{}, 7n, Mc.M.q(Mc.M.g(5n)),
          Mc.M.do([Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(5n))), mat_if]),
          s, RS1, b, CONT, qv, hq1, {==},
          Wk.wk.set_wr(funcs, True{}, 6n, Mc.M.f(2n, Mc.M.g(5n)),
            Mc.M.do([mat_if]), s, RS2, b, CONT, wx, hf2, {==},
            ?TODO)))
      +etg = Wk.wk.tag_of(x, s, tc, Bk.Term.Mat{k0, h, m}, 14, {==}, hat, {==})
      tif = Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(2)), wc.mat_else(),
        S0, b, CONT, Lg.No, 0, hevcond, {==}, telse)
      Wk.wk.loop_step(funcs, s, RS0, b, Q0, tc, 14, {==}, {==}, hic, etg,
        (%Equal.sym(Cr.Cir.Stmt, Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(14, 7), 0n)),
          Mc.Fn.walk.mat(), {==}) :
          Lg.Tot.go(funcs, True{}, _, S0, b, CONT, Lg.No);
         tif))


def wc.mat_case(dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m}),
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  ys: List<&2, A.Ag>, +sc: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Mat{k0, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Mat{k0, h, m})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, sc)),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
      A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, ys), s2), Lg.No):
  match ys:
    case Nil{}:
      Wk.wk.sc12(sc,
        s => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
          Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, s)),
          I.Cells.bytes(Hp.Cx.fi(x), N),
          s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
            A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, []), s2), Lg.No),
        hsc,
        b5 => b6 => b7 => b8 => b9 => b10 => b11 => b12 => b13 => b14 => b15 => b16 => (
          +scL = {[b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
          +n = List.length(&2, A.Ag, e)
          +funcs = R.Funcs(extra)
          +b = I.Cells.bytes(Hp.Cx.fi(x), N)
          +w = A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, [])
          -Q0 = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2) : Cr.Cir.State -> Type}
          -CONT = {s => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s, b, Q0, Lg.No) : Cr.Cir.State -> Type}
          +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, scL)
          +RS1 = Wk.wk.RS(tc, ca, ce, n, 2, scL)
          +S0 = Wk.wk.with_regs(M, RS0)
          +S1 = Wk.wk.with_regs(M, RS1)
          +hz = Wk.wk.chs_nil_zero(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs, ce, e, ca, hs)
          +hca = Wk.wk.wr_g(True{}, M, RS0, 1n)
          +heq0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(1n), Mc.M.c(0), S0, ca, 0, hca, {==})
          +hevcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), S0),
            Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{1}, heq0,
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), True{}, hz))
          +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Mat{k0, h, m}), Wk.wk.pot([]), N, hn,
            Wk.wk.size_pos(Bk.Term.Mat{k0, h, m}))
          +hres = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(S1, 4n), Some{2}, Wk.wk.wr_reg(M, RS1, 4n)) :
              {I.Mb.is(_, 2) && U32.is_zero(Lg.St.reg(S1, 1n)) == True{} : Bool};
            %Equal.sym(U32, Lg.St.reg(S1, 1n), ca, Wk.wk.wr_sreg(M, RS1, 1n)) :
              {I.Mb.is(Some{2}, 2) && U32.is_zero(_) == True{} : Bool};
            hz) : {Wk.wk.Res(x, S1, e, [], A.AW.waits{}) == True{} : Bool}}
          q = Wk.wk.fin(x, cregs, rs, fs, chs, st0, N, A.AW.waits{}, M, L, tc, ce, e, ca, [], scL, 2,
            hs, {==}, hL, hhw, hst, hfx, hout, houtn, hres)
          tdone = Wk.wk.loop_done(funcs, M, RS1, b, Q0, 2, {==}, {==}, q)
          tset = Wk.wk.set_wr1(funcs, True{}, 4n, Mc.M.c(2), M, RS0, b, CONT, 2, {==}, {==}, tdone)
          +etg = Wk.wk.tag_of(x, M, tc, Bk.Term.Mat{k0, h, m}, 14, {==}, hat, {==})
          +hic = Wk.wk.hic(x, M, cregs, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, tc, hs, himg)
          tif = Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(2)), wc.mat_else(),
            S0, b, CONT, Lg.No, 1, hevcond, {==}, tset)
          Wk.wk.loop_step(funcs, M, RS0, b, Q0, tc, 14, {==}, {==}, hic, etg,
            (%Equal.sym(Cr.Cir.Stmt, Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(14, 7), 0n)),
              Mc.Fn.walk.mat(), {==}) :
              Lg.Tot.go(funcs, True{}, _, S0, b, CONT, Lg.No);
             tif))))
    case Con{A.Ag{+q, +kn, +ax}, +rest}:
      Wk.wk.sc12(sc,
        s => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
          Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, s)),
          I.Cells.bytes(Hp.Cx.fi(x), N),
          s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
            A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k0, h, m}, e, Con{A.Ag{q, kn, ax}, rest}), s2), Lg.No),
        hsc,
        b5 => b6 => b7 => b8 => b9 => b10 => b11 => b12 => b13 => b14 => b15 => b16 =>
          wc.mat_con(dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, k0, h, m, ih, M, L, tc, ce, e, ca,
            q, kn, ax, rest, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
            hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn))

def wc.walk_mat(dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat,
  +k0: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m})) ->
  Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Mat{k0, h, m}):
  M => L => tc => ce => e => ca => ys => sc => hs => hsc => himg => hat => hwin => hn => hhw => hst => hfx => hout => houtn =>
    wc.mat_case(dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, k0, h, m, ih, M, L, tc, ce, e, ca, ys, sc,
      hs, hsc, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn)

