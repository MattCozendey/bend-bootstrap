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

def wp.hpick() -> {Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(11, 7), 0n)) == Mc.Fn.walk.prj() : Cr.Cir.Stmt}:
  {==}

def wp.UnpackSpec() -> Type:
  @+extra: List<&2, Cr.Cir.Func> -> @+in_func: Bool -> @+x: Hp.Cx -> @+st: Cr.Cir.State -> @+sv: List<&2, U32> ->
  @+L: List<&2, U32> -> @+rs: List<&2, Hp.Rt> -> @+fs: List<&2, A.AF> -> @+chs: List<&2, Hp.Ch> ->
  @+s: Nat -> @+o1: Nat -> @+o2: Nat -> @+o3: Nat -> @+o4: Nat -> @+c: U32 -> @+t: Bk.Term ->
  @+hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool} ->
  @+hr: {Lg.Reg(st, s) == Some{c} : Maybe<&2, U32>} ->
  @+hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, R.Regs.with(st, sv), L) == True{} : Bool} ->
  @+ho: {R.Unpack.outs(o1, o2, o3, o4, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool} ->
  Lg.Tot.go(R.Funcs(extra), in_func, Mc.M.fn_call(Mc.FN.unpack_pair(), [Mc.M.g(s)], [o1, o2, o3, o4], True{}), st,
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))),
    st2 => &L2:List<&2, U32> -> {R.Unpack.res(Lg.St.reg(st2, o1), Lg.St.reg(st2, o2), t) &&
      Hp.H(x, R.Regs.with(st2, sv), L2, R.Unpack.rts(t, Lg.St.reg(st2, o3), Lg.St.reg(st2, o4), rs), fs, chs) &&
      R.Kept(st, st2, L, [o1, o2, o3, o4]) && Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) &&
      R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
    Lg.No)

def wp.hk11() -> {U32.is_eq(11, 10) == False{} : Bool}:
  {==}

def wp.hk2(+h: Bk.Term) -> {Hp.V.tag(Bk.Term.Prj{h}) == 11 : U32}:
  {==}

def wp.peq0() -> {Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 0, 0) == 1 : U32}:
  {==}

def wp.pz20() -> {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 2, 0)) == True{} : Bool}:
  {==}

def wp.plenRS(+tc: U32, +ca: U32, +ce: U32, +n: Nat, +sc: List<&2, U32>) ->
  {List.length(&2, U32, Wk.wk.RS(tc, ca, ce, n, 0, sc)) == 5n+List.length(&2, U32, sc) : Nat}:
  {==}

def wp.pget1(+M: Cr.Cir.State, +tc: U32, +ca: U32, +ce: U32, +n: Nat, +sc: List<&2, U32>) ->
  {List.get(&2, U32, Wk.wk.RS(tc, ca, ce, n, 0, sc), 1n) == Some{ca} : Maybe<&2, U32>}:
  {==}

def wp.pnregs2(+M: Cr.Cir.State, +tc: U32, +ca: U32, +ce: U32, +n: Nat, +sc: List<&2, U32>) ->
  {Lg.St.nregs(Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, n, 0, sc))) == 5n+List.length(&2, U32, sc) : Nat}:
  Equal.trans(Nat, Lg.St.nregs(Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, n, 0, sc))),
    List.length(&2, U32, Wk.wk.RS(tc, ca, ce, n, 0, sc)), 5n+List.length(&2, U32, sc),
    Wk.wk.wr_nregs(M, Wk.wk.RS(tc, ca, ce, n, 0, sc)), wp.plenRS(tc, ca, ce, n, sc))

def wp.plr4(+sc: List<&2, U32>, +hsc: {List.length(&2, U32, sc) == 12n : Nat}) ->
  {Nat.is_lt(4n, 5n+List.length(&2, U32, sc)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, sc), 12n, hsc) : {Nat.is_lt(4n, 5n+_) == True{} : Bool}
  {==}

def wp.prj_set43() -> Cr.Cir.Stmt:
  Mc.M.set(4n, Mc.M.c(3))

def wp.prj_dec6() -> Cr.Cir.Stmt:
  Mc.M.dec(6n)

def wp.prj_set110() -> Cr.Cir.Stmt:
  Mc.M.set(1n, Mc.M.g(10n))

def wp.prj_set0f() -> Cr.Cir.Stmt:
  Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))

def wp.prj_st2() -> Cr.Cir.Stmt:
  Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(12n))

def wp.prj_make() -> Cr.Cir.Stmt:
  Cr.Cir.Stmt.make{10n,
    Mc.M.header(Mc.K.arg(), Mc.M.fld(Mc.M.g(9n), Mc.M.g(7n)),
      Mc.M.and(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(Mc.F.known())), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(9n), Mc.M.c(0))))),
    Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)}

def wp.prj_do_ok() -> Cr.Cir.Stmt:
  Mc.M.do([wp.prj_make(), wp.prj_st2(), wp.prj_set110(), wp.prj_set0f(), wp.prj_dec6()])

def wp.prj_if_ok() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(8n), Mc.M.c(2)), wp.prj_do_ok(), wp.prj_set43())

def wp.prj_call_u() -> Cr.Cir.Stmt:
  Mc.M.fn_call(Mc.FN.unpack_pair(), [Mc.M.g(6n)], [8n, 9n, 11n, 12n], True{})

def wp.prj_do_u() -> Cr.Cir.Stmt:
  Mc.M.do([wp.prj_call_u(), wp.prj_if_ok()])

def wp.prj_when_u() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.eq(Mc.M.g(16n), Mc.M.c(0)), wp.prj_do_u())

def wp.prj_set16() -> Cr.Cir.Stmt:
  Mc.M.set(16n, Mc.M.c(0))

def wp.prj_set15() -> Cr.Cir.Stmt:
  Mc.M.set(15n, Mc.M.tag(Mc.M.g(6n)))

def wp.prj_if_tags() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.con())), Mc.Fn.walk.prj.con(),
    Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(),
      Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word())))

def wp.prj_inner() -> Cr.Cir.Stmt:
  Mc.M.do([wp.prj_set15(), wp.prj_set16(), wp.prj_if_tags(), wp.prj_when_u()])

def wp.prj_set6() -> Cr.Cir.Stmt:
  Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(5n)))

def wp.prj_set7() -> Cr.Cir.Stmt:
  Mc.M.set(7n, Mc.M.q(Mc.M.g(5n)))

def wp.prj_set5() -> Cr.Cir.Stmt:
  Mc.M.set(5n, Mc.M.g(1n))

def wp.prj_if_w() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), wp.prj_inner(), wp.prj_set43())

def wp.prj_else() -> Cr.Cir.Stmt:
  Mc.M.do([wp.prj_set5(), wp.prj_set7(), wp.prj_set6(), wp.prj_if_w()])

def wp.ev_reg(+M: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat, +v: U32,
  +hget: {List.get(&2, U32, RS, k) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.g(k), Wk.wk.with_regs(M, RS)) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(k), Wk.wk.with_regs(M, RS)),
    List.get(&2, U32, RS, k), Some{v}, Wk.wk.wr_g(True{}, M, RS, k), hget)

def wp.hgo_ca(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool}) ->
  {Hp.Chs.go(Con{ag, rest}, x, st, ca) == True{} : Bool}:
  +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
  +hchs = Wk.wk.h_chs(x, st, L, rs, fs, chs1, hs)
  +hall = K.bool.and_l(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, Lg.St.cells(st))), hchs)
  +h1 = K.bool.and_r(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, st), hall)
  K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, st, ca), Hp.Chs.all(chs, x, st), h1)

def wp.lt_lenRS(+k: Nat, +tc: U32, +ca: U32, +ce: U32, +n: Nat, +sc: List<&2, U32>,
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) ->
  {Nat.is_lt(k, List.length(&2, U32, Wk.wk.RS(tc, ca, ce, n, 0, sc))) == True{} : Bool}:
  (%Equal.sym(Nat, List.length(&2, U32, Wk.wk.RS(tc, ca, ce, n, 0, sc)), 5n+List.length(&2, U32, sc),
      wp.plenRS(tc, ca, ce, n, sc)) : {Nat.is_lt(k, _) == True{} : Bool};
    (%Equal.sym(Nat, List.length(&2, U32, sc), 12n, hsc) : {Nat.is_lt(k, 5n+_) == True{} : Bool};
      hk))

def wp.lt_nregsRS(+k: Nat, +M: Cr.Cir.State, +tc: U32, +ca: U32, +ce: U32, +n: Nat, +sc: List<&2, U32>,
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) ->
  {Nat.is_lt(k, Lg.St.nregs(Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, n, 0, sc)))) == True{} : Bool}:
  (%Equal.sym(Nat, Lg.St.nregs(Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, n, 0, sc))), 5n+List.length(&2, U32, sc),
      wp.pnregs2(M, tc, ca, ce, n, sc)) : {Nat.is_lt(k, _) == True{} : Bool};
    (%Equal.sym(Nat, List.length(&2, U32, sc), 12n, hsc) : {Nat.is_lt(k, 5n+_) == True{} : Bool};
      hk))

def wp.set_seq_wr(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr, +rest: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +RS: List<&2, U32>, +b: Nat, -Q: Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, e, Wk.wk.with_regs(st, RS)) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, List.length(&2, U32, RS)) == True{} : Bool},
  q: Lg.Tot.go(funcs, in_func, rest, Wk.wk.with_regs(st, List.set(&2, U32, RS, r, v)), b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, rest}, Wk.wk.with_regs(st, RS), b, Q, Lg.No):
  +s = Wk.wk.with_regs(st, RS)
  +hr2 = {(%Equal.sym(Nat, Lg.St.nregs(Wk.wk.with_regs(st, RS)), List.length(&2, U32, RS), Wk.wk.wr_nregs(st, RS)) :
    {Nat.is_lt(r, _) == True{} : Bool}; hr) : {Nat.is_lt(r, Lg.St.nregs(Wk.wk.with_regs(st, RS))) == True{} : Bool}}
  Wk.wk.tot_set_seq(funcs, in_func, r, e, rest, s, b, Q, Lg.No, v, he, hr2,
    {(%Equal.sym(Cr.Cir.State, Lg.St.set(Wk.wk.with_regs(st, RS), r, v),
      Wk.wk.with_regs(st, List.set(&2, U32, RS, r, v)), Wk.wk.with_regs_set_eq(st, RS, r, v)) :
    Lg.Tot.go(funcs, in_func, rest, _, b, Q, Lg.No); q) :
    Lg.Tot.go(funcs, in_func, rest, Lg.St.set(Wk.wk.with_regs(st, RS), r, v), b, Q, Lg.No)})

def wp.store_seq_wr(+funcs: List<&2, Cr.Cir.Func>, +M: Cr.Cir.State, +RS: List<&2, U32>,
  +k: Nat, +ec: Cr.Cir.Expr, +ev: Cr.Cir.Expr, +rest: Cr.Cir.Stmt, +b: Nat, -Q: Cr.Cir.State -> Type,
  +c: U32, +v: U32,
  +hc: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(M, RS)) == Some{c} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval.in(True{}, ev, Wk.wk.with_regs(M, RS)) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == True{} : Bool},
  q: Lg.Tot.go(funcs, True{}, rest, Wk.wk.with_regs(Lg.St.store(M, k, c, v), RS), b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.store{k, ec, ev}, rest}, Wk.wk.with_regs(M, RS), b, Q, Lg.No):
  +s = Wk.wk.with_regs(M, RS)
  Wk.wk.tot_store_seq(funcs, True{}, k, ec, ev, rest, s, b, Q, Lg.No, c, v, hc, hv, hi,
    {(%Equal.sym(Cr.Cir.State, Lg.St.store(Wk.wk.with_regs(M, RS), k, c, v),
      Wk.wk.with_regs(Lg.St.store(M, k, c, v), RS), Wk.wk.wr_store(M, RS, k, c, v)) :
    Lg.Tot.go(funcs, True{}, rest, _, b, Q, Lg.No); q) :
    Lg.Tot.go(funcs, True{}, rest, Lg.St.store(Wk.wk.with_regs(M, RS), k, c, v), b, Q, Lg.No)})

def wp.tot_then_nop(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, t: Lg.Tot.go(funcs, in_func, s, st, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{s, Cr.Cir.Stmt.nop{}}, st, b, Q, Lg.No):
  Lg.tot.seq.go(funcs, in_func, s, Cr.Cir.Stmt.nop{}, st, b, Q, Lg.No,
    Lg.tot.wk.go(funcs, in_func, s, st, b, b, Q, x => Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.nop{}, x, b, Q, Lg.No),
      Lg.No, Lg.No, Wk.wk.nat_le_refl(b),
      x => q => Wk.wk.tot_nop(funcs, in_func, x, b, Q, Lg.No, q), k => x => h => h, t))

def wp.lt_len_set(+k: Nat, +X: List<&2, U32>, +r: Nat, +v: U32,
  +h: {Nat.is_lt(k, List.length(&2, U32, X)) == True{} : Bool}) ->
  {Nat.is_lt(k, List.length(&2, U32, List.set(&2, U32, X, r, v))) == True{} : Bool}:
  {(%Equal.sym(Nat, List.length(&2, U32, List.set(&2, U32, X, r, v)), List.length(&2, U32, X),
      Wk.wk.list_len_set(U32, X, r, v)) : {Nat.is_lt(k, _) == True{} : Bool}; h) :
    {Nat.is_lt(k, List.length(&2, U32, List.set(&2, U32, X, r, v))) == True{} : Bool}}

def wp.fin_gen(+x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +w: A.AW, +s2: Cr.Cir.State,
  +L: List<&2, U32>, +e2: List<&2, A.Ag>, +ys2: List<&2, A.Ag>,
  +hs: {Hp.H(x, Wk.wk.with_regs(s2, cregs), L, rs, fs,
    Con{Hp.Ch{Lg.St.reg(s2, 2n), e2}, Con{Hp.Ch{Lg.St.reg(s2, 1n), ys2}, chs}}) == True{} : Bool},
  +h17: {Nat.is_eq(Lg.St.nregs(s2), 17n) == True{} : Bool},
  +hL: {Nat.is_le(List.length(&2, U32, L), N) == True{} : Bool},
  +hhw: {R.Hw(st0, s2, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(s2), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(s2) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(s2) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(s2) == Lg.St.outn(st0) : U32},
  +hwn: {I.Mb.is(Lg.Reg(s2, 3n), U32.from_nat(List.length(&2, A.Ag, e2))) == True{} : Bool},
  +hres: {Wk.wk.Res(x, s2, e2, ys2, w) == True{} : Bool}) ->
  Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2):
  +B1 = Hp.H(x, Wk.wk.with_regs(s2, cregs), L, rs, fs,
    Con{Hp.Ch{Lg.St.reg(s2, 2n), e2}, Con{Hp.Ch{Lg.St.reg(s2, 1n), ys2}, chs}})
  +B2 = Nat.is_eq(Lg.St.nregs(s2), 17n)
  +B3 = Nat.is_le(List.length(&2, U32, L), N)
  +B4 = R.Hw(st0, s2, Hp.Cx.fi(x), N)
  +B5 = Nat.is_le(R.Stat(s2), R.Stat(st0))
  +B6 = I.Mb.is(Lg.Reg(s2, 3n), U32.from_nat(List.length(&2, A.Ag, e2)))
  +B7 = Wk.wk.Res(x, s2, e2, ys2, w)
  +post = K.bool.and_i(B1 && B2 && B3 && B4 && B5 && B6, B7,
    K.bool.and_i(B1 && B2 && B3 && B4 && B5, B6,
      K.bool.and_i(B1 && B2 && B3 && B4, B5,
        K.bool.and_i(B1 && B2 && B3, B4,
          K.bool.and_i(B1 && B2, B3, K.bool.and_i(B1, B2, hs, h17), hL), hhw), hst), hwn), hres)
  (L, (e2, (ys2, (post, (hfx, (hout, houtn))))))

def wp.h_chain_regs(+x: Hp.Cx, +s2: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e2: List<&2, A.Ag>,
  +ca: U32, +ys2: List<&2, A.Ag>,
  +hs: {Hp.H(x, Wk.wk.with_regs(s2, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e2}, Con{Hp.Ch{ca, ys2}, chs}}) == True{} : Bool},
  +hreg2: {Lg.St.reg(s2, 2n) == ce : U32},
  +hreg1: {Lg.St.reg(s2, 1n) == ca : U32}) ->
  {Hp.H(x, Wk.wk.with_regs(s2, cregs), L, rs, fs,
    Con{Hp.Ch{Lg.St.reg(s2, 2n), e2}, Con{Hp.Ch{Lg.St.reg(s2, 1n), ys2}, chs}}) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.reg(s2, 2n), ce, hreg2) :
    {Hp.H(x, Wk.wk.with_regs(s2, cregs), L, rs, fs,
      Con{Hp.Ch{_, e2}, Con{Hp.Ch{Lg.St.reg(s2, 1n), ys2}, chs}}) == True{} : Bool}
  %Equal.sym(U32, Lg.St.reg(s2, 1n), ca, hreg1) :
    {Hp.H(x, Wk.wk.with_regs(s2, cregs), L, rs, fs,
      Con{Hp.Ch{ce, e2}, Con{Hp.Ch{_, ys2}, chs}}) == True{} : Bool}
  hs

def wp.q_zero(+q: Bk.Quan, +hz: {U32.is_zero(Mc.Img.quan(q)) == True{} : Bool}) -> {q == Bk.Quan.Q0{} : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, hz)
    case Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, hz)

def wp.case_tup(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +k: Bool, ax: Bk.Term, +rest: List<&2, A.Ag>, R: Type,
  on_tup: @+r: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @+eq: {ax == Bk.Term.Tup{r, a, b} : Bk.Term} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) ==
      A.AM.walk.if(El.Quan.live(q), A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})) : A.AW} -> R,
  on_other: @+hnt: {U32.is_eq(Hp.V.tag(ax), Mc.T.tup()) == False{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AW.none{} : A.AW} -> R) -> R:
  match ax:
    case Bk.Term.Tup{+r, +a, +b}:
      on_tup(r, a, b, {==}, {==})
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
    case Bk.Term.Prj{_}:
      on_other({==}, {==})
    case Bk.Term.Enu{_}:
      on_other({==}, {==})
    case Bk.Term.Lab{_}:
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

def wp.len12_set(+sc: List<&2, U32>, +r: Nat, +v: U32,
  +hsc: {List.length(&2, U32, sc) == 12n : Nat}) ->
  {List.length(&2, U32, List.set(&2, U32, sc, r, v)) == 12n : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, sc, r, v)), List.length(&2, U32, sc), 12n,
    Wk.wk.list_len_set(U32, sc, r, v), hsc)

def wp.lenRS_17(+tc: U32, +ca: U32, +ce: U32, +n: Nat, +sc: List<&2, U32>,
  +hsc: {List.length(&2, U32, sc) == 12n : Nat}) ->
  {List.length(&2, U32, Wk.wk.RS(tc, ca, ce, n, 0, sc)) == 17n : Nat}:
  Equal.trans(Nat, List.length(&2, U32, Wk.wk.RS(tc, ca, ce, n, 0, sc)), 5n+List.length(&2, U32, sc), 17n,
    wp.plenRS(tc, ca, ce, n, sc),
    Equal.trans(Nat, 5n+List.length(&2, U32, sc), 5n+12n, 17n,
      Equal.cong(Nat, Nat, z => 5n+z, List.length(&2, U32, sc), 12n, hsc), {==}))

def wp.lt_len17(+k: Nat, +X: List<&2, U32>, +hlen: {List.length(&2, U32, X) == 17n : Nat},
  +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) ->
  {Nat.is_lt(k, List.length(&2, U32, X)) == True{} : Bool}:
  (%Equal.sym(Nat, List.length(&2, U32, X), 17n, hlen) : {Nat.is_lt(k, _) == True{} : Bool}; hk)

def wp.is_eq17_of_eq(+X: List<&2, U32>, +M: Cr.Cir.State, +hlen: {List.length(&2, U32, X) == 17n : Nat}) ->
  {Nat.is_eq(Lg.St.nregs(Wk.wk.with_regs(M, X)), 17n) == True{} : Bool}:
  +e1 = Wk.wk.wr_nregs(M, X)
  +e2 = Equal.trans(Nat, Lg.St.nregs(Wk.wk.with_regs(M, X)), List.length(&2, U32, X), 17n, e1, hlen)
  (%Equal.sym(Nat, Lg.St.nregs(Wk.wk.with_regs(M, X)), 17n, e2) : {Nat.is_eq(_, 17n) == True{} : Bool}; {==})

def wp.walk_prj_zero(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hq: {q == Bk.Quan.Q0{} : Bk.Quan}) ->
  {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AW.none{} : A.AW}:
  wp.case_tup(ds, h, e, q, k, ax, rest,
    {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AW.none{} : A.AW},
    r => a => b => eq => ew => (
      +hlf = Equal.trans(Bool, El.Quan.live(q), El.Quan.live(Bk.Quan.Q0{}), False{},
        Equal.cong(Bk.Quan, Bool, z => El.Quan.live(z), q, Bk.Quan.Q0{}, hq), {==})
      +eif = Equal.cong(Bool, A.AW, z => A.AM.walk.if(z,
          A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})),
        El.Quan.live(q), False{}, hlf)
      Equal.trans(A.AW, A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}),
        A.AM.walk.if(El.Quan.live(q),
          A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})),
        A.AW.none{}, ew,
        Equal.trans(A.AW,
          A.AM.walk.if(El.Quan.live(q),
            A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})),
          A.AM.walk.if(False{},
            A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})),
          A.AW.none{}, eif, {==}))),
    hnt => ew => ew)

def wp.hw_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +st0: Cr.Cir.State, +fi: U32, +N: Nat,
  +h: {R.Hw(st0, M, fi, N) == True{} : Bool}) ->
  {R.Hw(st0, Wk.wk.with_regs(M, RS), fi, N) == True{} : Bool}:
  +e = Wk.wk.with_regs_next(M, RS)
  +ec = Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(fi), N))),
    Lg.St.next(Wk.wk.with_regs(M, RS)), Lg.St.next(M), e)
  Equal.trans(Bool, R.Hw(st0, Wk.wk.with_regs(M, RS), fi, N), R.Hw(st0, M, fi, N), True{}, ec, h)

def wp.stat_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +st0: Cr.Cir.State,
  +h: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool}) ->
  {Nat.is_le(R.Stat(Wk.wk.with_regs(M, RS)), R.Stat(st0)) == True{} : Bool}:
  +e = Wk.wk.with_regs_stat(M, RS)
  +ec = Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(Wk.wk.with_regs(M, RS)), R.Stat(M), e)
  Equal.trans(Bool, Nat.is_le(R.Stat(Wk.wk.with_regs(M, RS)), R.Stat(st0)), Nat.is_le(R.Stat(M), R.Stat(st0)), True{}, ec, h)

def wp.fixed_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +st0: Cr.Cir.State,
  +h: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed}) ->
  {Lg.St.fixed(Wk.wk.with_regs(M, RS)) == Lg.St.fixed(st0) : Lg.St.Fixed}:
  Equal.trans(Lg.St.Fixed, Lg.St.fixed(Wk.wk.with_regs(M, RS)), Lg.St.fixed(M), Lg.St.fixed(st0),
    Wk.wk.with_regs_fixed(M, RS), h)

def wp.out_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +st0: Cr.Cir.State,
  +h: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>}) ->
  {Lg.St.out(Wk.wk.with_regs(M, RS)) == Lg.St.out(st0) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, Lg.St.out(Wk.wk.with_regs(M, RS)), Lg.St.out(M), Lg.St.out(st0),
    Wk.wk.with_regs_out(M, RS), h)

def wp.outn_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +st0: Cr.Cir.State,
  +h: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  {Lg.St.outn(Wk.wk.with_regs(M, RS)) == Lg.St.outn(st0) : U32}:
  Equal.trans(U32, Lg.St.outn(Wk.wk.with_regs(M, RS)), Lg.St.outn(M), Lg.St.outn(st0),
    Wk.wk.with_regs_outn(M, RS), h)

def wp.h_shift(+x: Hp.Cx, +M: Cr.Cir.State, +RS: List<&2, U32>, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, Wk.wk.with_regs(Wk.wk.with_regs(M, RS), cregs), L, rs, fs, chs) == True{} : Bool}:
  %Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Wk.wk.with_regs(M, RS), cregs), Wk.wk.with_regs(M, cregs),
    Wk.wk.with_regs_idem(M, RS, cregs)) :
    {Hp.H(x, _, L, rs, fs, chs) == True{} : Bool}
  hs

def wp.h_chain_at(+x: Hp.Cx, +M: Cr.Cir.State, +RS: List<&2, U32>, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +ce: U32, +e2: List<&2, A.Ag>, +ca: U32, +ys2: List<&2, A.Ag>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e2}, Con{Hp.Ch{ca, ys2}, chs}}) == True{} : Bool},
  +hreg2: {Lg.St.reg(Wk.wk.with_regs(M, RS), 2n) == ce : U32},
  +hreg1: {Lg.St.reg(Wk.wk.with_regs(M, RS), 1n) == ca : U32}) ->
  {Hp.H(x, Wk.wk.with_regs(Wk.wk.with_regs(M, RS), cregs), L, rs, fs,
    Con{Hp.Ch{Lg.St.reg(Wk.wk.with_regs(M, RS), 2n), e2},
      Con{Hp.Ch{Lg.St.reg(Wk.wk.with_regs(M, RS), 1n), ys2}, chs}}) == True{} : Bool}:
  %Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Wk.wk.with_regs(M, RS), cregs), Wk.wk.with_regs(M, cregs),
    Wk.wk.with_regs_idem(M, RS, cregs)) :
    {Hp.H(x, _, L, rs, fs, Con{Hp.Ch{Lg.St.reg(Wk.wk.with_regs(M, RS), 2n), e2},
      Con{Hp.Ch{Lg.St.reg(Wk.wk.with_regs(M, RS), 1n), ys2}, chs}}) == True{} : Bool}
  %Equal.sym(U32, Lg.St.reg(Wk.wk.with_regs(M, RS), 2n), ce, hreg2) :
    {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{_, e2},
      Con{Hp.Ch{Lg.St.reg(Wk.wk.with_regs(M, RS), 1n), ys2}, chs}}) == True{} : Bool}
  %Equal.sym(U32, Lg.St.reg(Wk.wk.with_regs(M, RS), 1n), ca, hreg1) :
    {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e2},
      Con{Hp.Ch{_, ys2}, chs}}) == True{} : Bool}
  hs

# the general path: register 16 is 0, so FN.unpack_pair splits the argument
# the cells of an unpack fit in the Prj's measure: cost(t) <= 2 + pot(t)
def wp.ucost_fst_le(a: Bk.Term) -> {Nat.is_le(R.Unpack.cost_fst(a), 2n+Wk.wk.pot_fst(a)) == True{} : Bool}:
  match a:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def wp.ucost_le(t: Bk.Term) -> {Nat.is_le(R.Unpack.cost(t), 2n+Wk.wk.pot_tm(t)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, +a, _}:
      wp.ucost_fst_le(a)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# |L| + (2 (1 + s) + p) <= 2 + n, 1 <= s, c <= 2 + p: c + |L| <= n
def wp.arith_cost(+a: Nat, +s: Nat, +p: Nat, +n: Nat, +c: Nat,
  +hn: {Nat.is_le(Nat.add(a, Nat.add(Nat.mul(2n, 1n+s), p)), 2n+n) == True{} : Bool},
  +hs: {Nat.is_le(1n, s) == True{} : Bool},
  +hc: {Nat.is_le(c, 2n+p) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(c, a), n) == True{} : Bool}:
  +size = Nat.mul(2n, 1n+s)
  +four = Wk.wk.nat_mul_le_r(2n, 2n, 1n+s, N.toT(Nat.is_le(1n, s), hs))
  +cost = N.le_trans(2n+c, 4n+p, Nat.add(size, p),
    N.toT(Nat.is_le(c, 2n+p), hc), N.add_mono(4n, size, p, p, four, N.le_refl(p)))
  +bound = N.le_trans(Nat.add(a, 2n+c), Nat.add(a, Nat.add(size, p)), 2n+n,
    N.add_mono(a, a, 2n+c, Nat.add(size, p), N.le_refl(a), cost),
    N.toT(Nat.is_le(Nat.add(a, Nat.add(size, p)), 2n+n), hn))
  Wk.wk.fromT(Nat.is_le(Nat.add(c, a), n),
    N.le_rw_l(Nat.add(a, 2n+c), 2n+Nat.add(c, a), 2n+n, Wk.wk.nat_add_comm(a, 2n+c), bound))

def wp.bytes_le(+fi: U32, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)) == True{} : Bool}:
  Wk.wk.fromT(Nat.is_le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)),
    Wk.wk.nat_mul_le_r(16n, Nat.add(U32.to_nat(fi), a), Nat.add(U32.to_nat(fi), b),
      Wk.wk.nat_add_le_r(U32.to_nat(fi), a, b, N.toLe(a, b, h))))

# the arguments of FN.unpack_pair from the chain: wx is held, counted, in L
def wp.wx_hn_of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +ax: Bk.Term,
  info: {K.Mem(L, ca) == True{} : Bool} &
    ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, ax) == True{} : Bool} &
     ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool} &
      ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool} &
       {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool})))) ->
  {Hp.V.Held(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, ax) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool}:
  match info:
    case Tuple{_, Tuple{+h2, Tuple{+h3, Tuple{+h4, _}}}}:
      +wx = Hp.Fd(2n, Lg.St.cells(st), ca)
      +A1 = Hp.V.in(x, st, L, wx)
      +A2 = Hp.V.is(Hp.V.at(x, st, wx, 0n), ax)
      +A3 = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), wx, 0n)
      +A4 = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), wx), x, st, L)
      K.bool.and_i(A1 && A2 && A3, A4,
        K.bool.and_i(A1 && A2, A3, K.bool.and_i(A1, A2, h4, K.bool.and_l(A2, A3, h2)), K.bool.and_r(A2, A3, h2)), h3)

# Registers after FN.unpack_pair: the kept ones, and four new ones
def wp.lhd(b: List<&2, U32>, +d: U32) -> U32:
  match b:
    case Nil{}:
      d
    case Con{y, _}:
      y

def wp.ltl(b: List<&2, U32>) -> List<&2, U32>:
  match b:
    case Nil{}:
      Nil{}
    case Con{_, yr}:
      yr

def wp.kfix(a: List<&2, U32>, +b: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) -> List<&2, U32>:
  match a:
    case Nil{}:
      Nil{}
    case Con{+x, xr}:
      Con{Bool.pick(U32, K.Has(ws, i), wp.lhd(b, x), x), wp.kfix(xr, wp.ltl(b), ws, 1n+i)}

def wp.kfix_eq(+a: List<&2, U32>, +b: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h: {Lg.Regs.kept(a, b, ws, i) == True{} : Bool}) -> {b == wp.kfix(a, b, ws, i) : List<&2, U32>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr}:
      +h1 = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h)
      +ih = wp.kfix_eq(xr, yr, ws, 1n+i, K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h))
      K.bool.case(K.Has(ws, i),
        {Con{y, yr} == Con{Bool.pick(U32, K.Has(ws, i), y, x), wp.kfix(xr, yr, ws, 1n+i)} : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, K.Has(ws, i), True{}, ht) :
            {Con{y, yr} == Con{Bool.pick(U32, _, y, x), wp.kfix(xr, yr, ws, 1n+i)} : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{y, z}, yr, wp.kfix(xr, yr, ws, 1n+i), ih)),
        hf => (
          +heq = {(%hf : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; h1) : {U32.is_eq(x, y) == True{} : Bool}}
          +exy = Wk.wk.u32_eq_ok(x, y, heq)
          %Equal.sym(Bool, K.Has(ws, i), False{}, hf) :
            {Con{y, yr} == Con{Bool.pick(U32, _, y, x), wp.kfix(xr, yr, ws, 1n+i)} : List<&2, U32>}
          %Equal.sym(U32, x, y, exy) : {Con{y, yr} == Con{_, wp.kfix(xr, yr, ws, 1n+i)} : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{y, z}, yr, wp.kfix(xr, yr, ws, 1n+i), ih)))
    case Nil{} Con{_, _}:
      K.bool.ff({b == wp.kfix(a, b, ws, i) : List<&2, U32>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({b == wp.kfix(a, b, ws, i) : List<&2, U32>}, h)

def wp.regs_k(+a: List<&2, U32>, +ry: List<&2, U32>, +ws: List<&2, Nat>, -G: List<&2, U32> -> Type,
  +h: {Lg.Regs.kept(a, ry, ws, 0n) == True{} : Bool}, k: G(wp.kfix(a, ry, ws, 0n))) -> G(ry):
  %Equal.sym(List<&2, U32>, ry, wp.kfix(a, ry, ws, 0n), wp.kfix_eq(a, ry, ws, 0n, h)) : G(_)
  k

# the facts of FN.unpack_pair's end (R.unpack.spec), at the Prj's registers
def wp.UQ(+x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs1: List<&2, Hp.Ch>,
  +ax: Bk.Term, +S: Cr.Cir.State, +L: List<&2, U32>, +y: Cr.Cir.State, +L2: List<&2, U32>) -> Bool:
  R.Unpack.res(Lg.St.reg(y, 8n), Lg.St.reg(y, 9n), ax) &&
    Hp.H(x, R.Regs.with(y, cregs), L2, R.Unpack.rts(ax, Lg.St.reg(y, 11n), Lg.St.reg(y, 12n), rs), fs, chs1) &&
    R.Kept(S, y, L, [8n, 9n, 11n, 12n]) && Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L))) &&
    R.Hw(S, y, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L))) && Nat.is_le(R.Stat(y), R.Stat(S)) &&
    I.ImgOK.agree(x, Lg.St.cells(S), Lg.St.cells(y))

def wp.uq_elim(+x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs1: List<&2, Hp.Ch>,
  +ax: Bk.Term, +S: Cr.Cir.State, +L: List<&2, U32>, +y: Cr.Cir.State, +L2: List<&2, U32>, -G: Type,
  +hq: {wp.UQ(x, cregs, rs, fs, chs1, ax, S, L, y, L2) == True{} : Bool},
  k: @+h1: {R.Unpack.res(Lg.St.reg(y, 8n), Lg.St.reg(y, 9n), ax) == True{} : Bool} ->
    @+h2: {Hp.H(x, R.Regs.with(y, cregs), L2, R.Unpack.rts(ax, Lg.St.reg(y, 11n), Lg.St.reg(y, 12n), rs), fs, chs1) == True{} : Bool} ->
    @+h3: {R.Kept(S, y, L, [8n, 9n, 11n, 12n]) == True{} : Bool} ->
    @+h4: {Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L))) == True{} : Bool} ->
    @+h5: {R.Hw(S, y, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L))) == True{} : Bool} ->
    @+h6: {Nat.is_le(R.Stat(y), R.Stat(S)) == True{} : Bool} ->
    @+h7: {I.ImgOK.agree(x, Lg.St.cells(S), Lg.St.cells(y)) == True{} : Bool} -> G) -> G:
  +A1 = R.Unpack.res(Lg.St.reg(y, 8n), Lg.St.reg(y, 9n), ax)
  +A2 = Hp.H(x, R.Regs.with(y, cregs), L2, R.Unpack.rts(ax, Lg.St.reg(y, 11n), Lg.St.reg(y, 12n), rs), fs, chs1)
  +A3 = R.Kept(S, y, L, [8n, 9n, 11n, 12n])
  +A4 = Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L)))
  +A5 = R.Hw(S, y, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L)))
  +A6 = Nat.is_le(R.Stat(y), R.Stat(S))
  +A7 = I.ImgOK.agree(x, Lg.St.cells(S), Lg.St.cells(y))
  +p6 = K.bool.and_l(A1 && A2 && A3 && A4 && A5 && A6, A7, hq)
  +p5 = K.bool.and_l(A1 && A2 && A3 && A4 && A5, A6, p6)
  +p4 = K.bool.and_l(A1 && A2 && A3 && A4, A5, p5)
  +p3 = K.bool.and_l(A1 && A2 && A3, A4, p4)
  +p2 = K.bool.and_l(A1 && A2, A3, p3)
  k(K.bool.and_l(A1, A2, p2), K.bool.and_r(A1, A2, p2), K.bool.and_r(A1 && A2, A3, p3), K.bool.and_r(A1 && A2 && A3, A4, p4),
    K.bool.and_r(A1 && A2 && A3 && A4, A5, p5), K.bool.and_r(A1 && A2 && A3 && A4 && A5, A6, p6),
    K.bool.and_r(A1 && A2 && A3 && A4 && A5 && A6, A7, hq))

# the goal after FN.unpack_pair
def wp.GOAL(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +y: Cr.Cir.State) -> Type:
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([wp.prj_if_ok()]), y,
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No),
    Lg.No)

def wp.HS(+x: Hp.Cx, +M: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Bool:
  Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}})

def wp.HN(+L: List<&2, U32>, +h: Bk.Term, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +N: Nat) -> Bool:
  Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N)

def wp.case_tup2(+ds: List<&2, Bk.Def>, +h: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +k: Bool, ax: Bk.Term, +rest: List<&2, A.Ag>, +ok: U32, +wb: U32, +ra: U32, +rb: U32, +rs: List<&2, Hp.Rt>, R: Type,
  on_tup: @+r: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @+eq: {ax == Bk.Term.Tup{r, a, b} : Bk.Term} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) ==
      A.AM.walk.if(El.Quan.live(q), A.AM.walk(ds, h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})) : A.AW} -> R,
  on_other: @+ew: {A.AM.walk(ds, Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AW.none{} : A.AW} ->
    @+eres: {R.Unpack.res(ok, wb, ax) == U32.is_eq(ok, 1) : Bool} ->
    @+erts: {R.Unpack.rts(ax, ra, rb, rs) == rs : List<&2, Hp.Rt>} ->
    @+ecost: {R.Unpack.cost(ax) == 0n : Nat} -> R) -> R:
  match ax:
    case Bk.Term.Tup{+r, +a, +b}:
      on_tup(r, a, b, {==}, {==})
    case Bk.Term.Var{_}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Ref{_}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Ann{_, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Let{_, _, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Typ{_}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Min{_, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.All{_, _, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Lam{_, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.App{_, _, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Sig{_, _, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Prj{_}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Enu{_}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Lab{_}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Mat{_, _, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Efq{}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Eql{_, _, _}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Rfl{}:
      on_other({==}, {==}, {==}, {==})
    case Bk.Term.Rwt{_, _, _}:
      on_other({==}, {==}, {==}, {==})

# a non-pair: ok is 1, so the walk gives none
def wp.au_none(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32,
  +hn: {wp.HN(L, h, q, k, ax, rest, N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +z8: U32, +z9: U32, +z11: U32, +z12: U32, Yb: Cr.Cir.State, +L2: List<&2, U32>,
  +hq: {wp.UQ(x, cregs, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, ax,
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0]),
    L, Wk.wk.with_regs(Yb, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), z8, z9, r10, z11, z12, r13, r14, r15, 0]), L2) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}) == A.AW.none{} : A.AW},
  +eres: {R.Unpack.res(z8, z9, ax) == U32.is_eq(z8, 1) : Bool},
  +erts: {R.Unpack.rts(ax, z11, z12, rs) == rs : List<&2, Hp.Rt>},
  +ecost: {R.Unpack.cost(ax) == 0n : Nat}) ->
  wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest,
    Wk.wk.with_regs(Yb, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), z8, z9, r10, z11, z12, r13, r14, r15, 0])):
  match Yb:
    case Cr.Cir.State{_, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, Lg.St.cells(M), ca)
      +wq0 = Hp.Qn(Lg.St.cells(M), ca)
      +Y0 = {[tc, ca, ce, nn, 0, ca, wx, wq0, r8, r9, r10, r11, r12, r13, r14, r15, 0] : List<&2, U32>}
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0] : List<&2, U32>}
      +RS4 = {[tc, ca, ce, nn, 3, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0] : List<&2, U32>}
      +Y = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +Y4 = {Cr.Cir.State{RS4, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +S = Wk.wk.with_regs(M, Y0)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +ys = {Con{A.Ag{q, k, ax}, rest} : List<&2, A.Ag>}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, ys), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      wp.uq_elim(x, cregs, rs, fs, chs1, ax, S, L, Y, L2,
        wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest, Y), hq,
        h1 => h2 => h3 => h4 => h5 => h6 => h7 => (
          +hz8 = Equal.trans(Bool, U32.is_eq(z8, 1), R.Unpack.res(z8, z9, ax), True{},
            Equal.sym(Bool, R.Unpack.res(z8, z9, ax), U32.is_eq(z8, 1), eres), h1)
          +ez8 = Wk.wk.u32_eq_ok(z8, 1, hz8)
          +hev0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(8n), Mc.M.c(2), Y, z8, 2, Wk.wk.wr_g(True{}, Y, YR, 8n), {==})
          +hev = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(8n), Mc.M.c(2)), Y),
            Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, z8, 2)}, Some{0}, hev0,
            Equal.cong(U32, Maybe<&2, U32>, z => Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, z, 2)}, z8, 1, ez8))
          +hsame = K.bool.and_r(Hp.Agree(L, Lg.St.cells(S), cy), R.Same(S, Y, [8n, 9n, 11n, 12n]), h3)
          +hs4 = {(%erts : {Hp.H(x, R.Regs.with(Y, cregs), L2, _, fs, chs1) == True{} : Bool}; h2) :
            {Hp.H(x, R.Regs.with(Y, cregs), L2, rs, fs, chs1) == True{} : Bool}}
          +h4c = {(%ecost : {Nat.is_le(List.length(&2, U32, L2), Nat.add(_, List.length(&2, U32, L))) == True{} : Bool}; h4) :
            {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool}}
          +h5c = {(%ecost : {R.Hw(S, Y, Hp.Cx.fi(x), Nat.add(_, List.length(&2, U32, L))) == True{} : Bool}; h5) :
            {R.Hw(S, Y, Hp.Cx.fi(x), List.length(&2, U32, L)) == True{} : Bool}}
          +hLN = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(ys), N, hn,
            Wk.wk.size_pos(Bk.Term.Prj{h}))
          +hL = Wk.wk.nat_le_trans(List.length(&2, U32, L2), List.length(&2, U32, L), N, h4c, hLN)
          +hhw4 = Wk.wk.hw_trans(st0, S, Y, Hp.Cx.fi(x), N, List.length(&2, U32, L), N,
            wp.hw_wr(M, Y0, st0, Hp.Cx.fi(x), N, hhw), h5c, N.le_refl(N), N.toLe(List.length(&2, U32, L), N, hLN))
          +hst4 = Wk.wk.nat_le_trans(R.Stat(Y), R.Stat(S), R.Stat(st0), h6, wp.stat_wr(M, Y0, st0, hst))
          +hfx4 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y), Lg.St.fixed(S), Lg.St.fixed(st0),
            Wk.wk.same_fixed(S, Y, [8n, 9n, 11n, 12n], hsame), wp.fixed_wr(M, Y0, st0, hfx))
          +hout4 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y), Lg.St.out(S), Lg.St.out(st0),
            Wk.wk.same_out(S, Y, [8n, 9n, 11n, 12n], hsame), wp.out_wr(M, Y0, st0, hout))
          +houtn4 = Equal.trans(U32, Lg.St.outn(Y), Lg.St.outn(S), Lg.St.outn(st0),
            Wk.wk.same_outn(S, Y, [8n, 9n, 11n, 12n], hsame), wp.outn_wr(M, Y0, st0, houtn))
          (%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, ys), A.AW.none{}, ew) :
            Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_if_ok()]), Y, b,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b,
                s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No);
          wp.tot_then_nop(funcs, True{}, wp.prj_if_ok(), Y, b,
            s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s3), Lg.No),
            Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(8n), Mc.M.c(2)), wp.prj_do_ok(), wp.prj_set43(), Y, b,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s3), Lg.No),
              Lg.No, 0, hev, {==},
              Wk.wk.set_wr1(funcs, True{}, 4n, Mc.M.c(3), Y, YR, b,
                s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s3), Lg.No),
                3, {==}, {==},
                Wk.wk.loop_done(funcs, Y, RS4, b, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, s3), 3, {==}, {==},
                  wp.fin_gen(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, Y4, L2, e, ys,
                    hs4, {==}, hL, hhw4, hst4, hfx4, hout4, houtn4, Wk.wk.u32_eq_refl(nn), Wk.wk.u32_eq_refl(3)))))))))


# 1 + cost + pot of the first part of a pair, against its pot as a pair
def wp.cp2(b: Bk.Term) -> {Nat.is_le(1n+Wk.wk.pot_fst(b), 2n+Wk.wk.pot_lab(b)) == True{} : Bool}:
  match b:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, +c, _}:
      Wk.wk.pot_lab_le1(c)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def wp.cost_pot(a: Bk.Term) ->
  {Nat.is_le(1n+Nat.add(R.Unpack.cost_fst(a), Wk.wk.pot_tm(a)), 2n+Wk.wk.pot_fst(a)) == True{} : Bool}:
  match a:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, +b, _}:
      wp.cp2(b)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# add(c, add(m, p)) == add(m, add(c, p))
def wp.add_swap(+c: Nat, +m: Nat, +p: Nat) -> {Nat.add(c, Nat.add(m, p)) == Nat.add(m, Nat.add(c, p)) : Nat}:
  Equal.trans(Nat, Nat.add(c, Nat.add(m, p)), Nat.add(Nat.add(c, m), p), Nat.add(m, Nat.add(c, p)),
    Equal.sym(Nat, Nat.add(Nat.add(c, m), p), Nat.add(c, Nat.add(m, p)), N.add_assoc(c, m, p)),
    Equal.trans(Nat, Nat.add(Nat.add(c, m), p), Nat.add(Nat.add(m, c), p), Nat.add(m, Nat.add(c, p)),
      Equal.cong(Nat, Nat, z => Nat.add(z, p), Nat.add(c, m), Nat.add(m, c), Z.add.comm(c, m)),
      N.add_assoc(m, c, p)))

# the walk's measure after the new argument: l4 <= 1 + c + l, with hn of the Prj
def wp.tup_arith(+l: Nat, +l4: Nat, +s: Nat, +c: Nat, +pt: Nat, +pf: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(l, Nat.add(Nat.mul(2n, 1n+s), pf)), 2n+n) == True{} : Bool},
  +hcp: {Nat.is_le(1n+Nat.add(c, pt), 2n+pf) == True{} : Bool},
  +hl4: {Nat.is_le(l4, 1n+Nat.add(c, l)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, s), pt)), 2n+n) == True{} : Bool}:
  +M = Nat.mul(2n, s)
  +X = Nat.add(M, pt)
  +e1 = {Wk.wk.nat_mul2_add(1n, s) : {Nat.mul(2n, 1n+s) == 2n+M : Nat}}
  +hn2 = N.le_rw_l(Nat.add(l, Nat.add(Nat.mul(2n, 1n+s), pf)), Nat.add(l, 2n+Nat.add(M, pf)), 2n+n,
    Equal.cong(Nat, Nat, z => Nat.add(l, Nat.add(z, pf)), Nat.mul(2n, 1n+s), 2n+M, e1),
    N.toLe(Nat.add(l, Nat.add(Nat.mul(2n, 1n+s), pf)), 2n+n, hn))
  +B1 = Wk.wk.nat_add_le_r(M, 1n+Nat.add(c, pt), 2n+pf, N.toLe(1n+Nat.add(c, pt), 2n+pf, hcp))
  +B2 = Wk.wk.nat_add_le_r(l, Nat.add(M, 1n+Nat.add(c, pt)), Nat.add(M, 2n+pf), B1)
  +ER = Equal.trans(Nat, Nat.add(M, 2n+pf), 1n+Nat.add(M, 1n+pf), 2n+Nat.add(M, pf),
    N.add_succ_r(M, 1n+pf), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(M, 1n+pf), 1n+Nat.add(M, pf), N.add_succ_r(M, pf)))
  +B3 = N.le_rw_r(Nat.add(l, Nat.add(M, 1n+Nat.add(c, pt))), Nat.add(l, Nat.add(M, 2n+pf)), Nat.add(l, 2n+Nat.add(M, pf)),
    Equal.cong(Nat, Nat, z => Nat.add(l, z), Nat.add(M, 2n+pf), 2n+Nat.add(M, pf), ER), B2)
  +B4 = N.le_trans(Nat.add(l, Nat.add(M, 1n+Nat.add(c, pt))), Nat.add(l, 2n+Nat.add(M, pf)), 2n+n, B3, hn2)
  +A2 = N.add_mono(l4, 1n+Nat.add(c, l), X, X, N.toLe(l4, 1n+Nat.add(c, l), hl4), N.le_refl(X))
  +EL1 = Equal.trans(Nat, Nat.add(Nat.add(c, l), X), Nat.add(Nat.add(l, c), X), Nat.add(l, Nat.add(c, X)),
    Equal.cong(Nat, Nat, z => Nat.add(z, X), Nat.add(c, l), Nat.add(l, c), Z.add.comm(c, l)),
    N.add_assoc(l, c, X))
  +EL = Equal.trans(Nat, 1n+Nat.add(Nat.add(c, l), X), 1n+Nat.add(l, Nat.add(M, Nat.add(c, pt))), Nat.add(l, Nat.add(M, 1n+Nat.add(c, pt))),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(c, l), X), Nat.add(l, Nat.add(M, Nat.add(c, pt))),
      Equal.trans(Nat, Nat.add(Nat.add(c, l), X), Nat.add(l, Nat.add(c, X)), Nat.add(l, Nat.add(M, Nat.add(c, pt))), EL1,
        Equal.cong(Nat, Nat, z => Nat.add(l, z), Nat.add(c, X), Nat.add(M, Nat.add(c, pt)), wp.add_swap(c, M, pt)))),
    Equal.trans(Nat, 1n+Nat.add(l, Nat.add(M, Nat.add(c, pt))), Nat.add(l, 1n+Nat.add(M, Nat.add(c, pt))), Nat.add(l, Nat.add(M, 1n+Nat.add(c, pt))),
      Equal.sym(Nat, Nat.add(l, 1n+Nat.add(M, Nat.add(c, pt))), 1n+Nat.add(l, Nat.add(M, Nat.add(c, pt))), N.add_succ_r(l, Nat.add(M, Nat.add(c, pt)))),
      Equal.cong(Nat, Nat, z => Nat.add(l, z), 1n+Nat.add(M, Nat.add(c, pt)), Nat.add(M, 1n+Nat.add(c, pt)),
        Equal.sym(Nat, Nat.add(M, 1n+Nat.add(c, pt)), 1n+Nat.add(M, Nat.add(c, pt)), N.add_succ_r(M, Nat.add(c, pt))))))
  +B5 = N.le_rw_l(Nat.add(l, Nat.add(M, 1n+Nat.add(c, pt))), 1n+Nat.add(Nat.add(c, l), X), 2n+n,
    Equal.sym(Nat, 1n+Nat.add(Nat.add(c, l), X), Nat.add(l, Nat.add(M, 1n+Nat.add(c, pt))), EL), B4)
  Wk.wk.fromT(Nat.is_le(Nat.add(l4, X), 2n+n), N.le_trans(Nat.add(l4, X), 1n+Nat.add(Nat.add(c, l), X), 2n+n, A2, B5))

# the same bound gives 1 + c + l <= n
def wp.tup_arith_n(+l: Nat, +s: Nat, +c: Nat, +pt: Nat, +pf: Nat, +n: Nat,
  +hn: {Nat.is_le(Nat.add(l, Nat.add(Nat.mul(2n, 1n+s), pf)), 2n+n) == True{} : Bool},
  +hcp: {Nat.is_le(1n+Nat.add(c, pt), 2n+pf) == True{} : Bool},
  +hs: {Nat.is_le(1n, s) == True{} : Bool}) ->
  {Nat.is_le(1n+Nat.add(c, l), n) == True{} : Bool}:
  +h = wp.tup_arith(l, 1n+Nat.add(c, l), s, c, pt, pf, n, hn, hcp, Wk.wk.fromT(Nat.is_le(1n+Nat.add(c, l), 1n+Nat.add(c, l)), N.le_refl(1n+Nat.add(c, l))))
  Wk.wk.le_of_hn(1n+Nat.add(c, l), s, pt, n, h, hs)

# d is not c when c is in L and d is not
def wp.mem_ne(+L: List<&2, U32>, +c: U32, +d: U32,
  +hc: {K.Mem(L, c) == True{} : Bool}, +hd: {K.Mem(L, d) == False{} : Bool}) ->
  {U32.is_eq(d, c) == False{} : Bool}:
  K.bool.case(U32.is_eq(d, c), {U32.is_eq(d, c) == False{} : Bool},
    ht => (
      +e = Wk.wk.u32_eq_ok(d, c, ht)
      +hd2 = {(%e : {K.Mem(L, _) == False{} : Bool}; hd) : {K.Mem(L, c) == False{} : Bool}}
      K.bool.tf2({U32.is_eq(d, c) == False{} : Bool}, K.Mem(L, c), hc, hd2)),
    hf => hf)

# a cell stays a cell past a make, when next only grows
def wp.is_cell_mk(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +c: U32,
  +hle: {U32.is_le(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, v))) == True{} : Bool},
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(R.Make.st(st, r, v), c) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +eim = RP.pr.make_image(st, r, v)
  +efi = RP.pr.make_first(st, r, v)
  RP.pr.or_elim(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
    {Lg.St.is_cell(st2, c) == True{} : Bool}, hic,
    himg => K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st2)),
      U32.is_le(Lg.St.first(st2), c) && U32.is_lt(c, Lg.St.next(st2)),
      Equal.trans(Bool, Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st2)),
        Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(c)) && U32.is_le(c, z), Lg.St.image(st2), Lg.St.image(st), eim), himg)),
    hown => K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st2)),
      U32.is_le(Lg.St.first(st2), c) && U32.is_lt(c, Lg.St.next(st2)),
      K.bool.and_i(U32.is_le(Lg.St.first(st2), c), U32.is_lt(c, Lg.St.next(st2)),
        Equal.trans(Bool, U32.is_le(Lg.St.first(st2), c), U32.is_le(Lg.St.first(st), c), True{},
          Equal.cong(U32, Bool, z => U32.is_le(z, c), Lg.St.first(st2), Lg.St.first(st), efi),
          K.bool.and_l(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), hown)),
        RP.pr.u32_lt_le_trans(c, Lg.St.next(st), Lg.St.next(st2),
          K.bool.and_r(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), hown), hle))))

# a live quantity: its code is not 0
def wp.live_of(q: Bk.Quan, +hz: {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}) -> {El.Quan.live(q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.tf({El.Quan.live(Bk.Quan.Q0{}) == True{} : Bool}, hz)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}
def wp.word_and_zero(+n: Nat, w: Word(n)) -> {Word.and(n, w, K.word.zero(n)) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wp.word_and_zero(p, wt))
        case WCon{True{}, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wp.word_and_zero(p, wt))

def wp.word_bit(+n: Nat, +k: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match k:
        case 0n:
          WCon{True{}, K.word.zero(p)}
        case 1n+j:
          WCon{False{}, wp.word_bit(p, j)}

def wp.word_and_bit_step(+p: Nat, +j: Nat, +wt: Word(p),
  r: Or({Word.and(p, wt, wp.word_bit(p, j)) == wp.word_bit(p, j) : Word(p)}, {Word.and(p, wt, wp.word_bit(p, j)) == K.word.zero(p) : Word(p)})) ->
  Or({Word.and(1n+p, WCon{False{}, wt}, wp.word_bit(1n+p, 1n+j)) == wp.word_bit(1n+p, 1n+j) : Word(1n+p)},
     {Word.and(1n+p, WCon{False{}, wt}, wp.word_bit(1n+p, 1n+j)) == K.word.zero(1n+p) : Word(1n+p)}):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wp.word_bit(p, j)), wp.word_bit(p, j), e)}
    case Inr{e}:
      Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wp.word_bit(p, j)), K.word.zero(p), e)}

def wp.word_and_bit_step_t(+p: Nat, +j: Nat, +wt: Word(p),
  r: Or({Word.and(p, wt, wp.word_bit(p, j)) == wp.word_bit(p, j) : Word(p)}, {Word.and(p, wt, wp.word_bit(p, j)) == K.word.zero(p) : Word(p)})) ->
  Or({Word.and(1n+p, WCon{True{}, wt}, wp.word_bit(1n+p, 1n+j)) == wp.word_bit(1n+p, 1n+j) : Word(1n+p)},
     {Word.and(1n+p, WCon{True{}, wt}, wp.word_bit(1n+p, 1n+j)) == K.word.zero(1n+p) : Word(1n+p)}):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wp.word_bit(p, j)), wp.word_bit(p, j), e)}
    case Inr{e}:
      Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wp.word_bit(p, j)), K.word.zero(p), e)}

def wp.word_and_bit(+n: Nat, +k: Nat, w: Word(n)) ->
  Or({Word.and(n, w, wp.word_bit(n, k)) == wp.word_bit(n, k) : Word(n)}, {Word.and(n, w, wp.word_bit(n, k)) == K.word.zero(n) : Word(n)}):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Inr{{==}}
    case 1n+p:
      match k w:
        case 0n WCon{True{}, +wt}:
          Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wp.word_and_zero(p, wt))}
        case 0n WCon{False{}, +wt}:
          Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wp.word_and_zero(p, wt))}
        case 1n+j WCon{False{}, +wt}:
          wp.word_and_bit_step(p, j, wt, wp.word_and_bit(p, j, wt))
        case 1n+j WCon{True{}, +wt}:
          wp.word_and_bit_step_t(p, j, wt, wp.word_and_bit(p, j, wt))

def wp.u32_and_known_of(+w: Word(32n),
  r: Or({Word.and(32n, w, wp.word_bit(32n, 11n)) == wp.word_bit(32n, 11n) : Word(32n)},
        {Word.and(32n, w, wp.word_bit(32n, 11n)) == K.word.zero(32n) : Word(32n)})) ->
  {U32.and(U32{w}, Mc.F.known()) == Bool.pick(U32, U32.is_ne(U32.and(U32{w}, Mc.F.known()), 0), Mc.F.known(), 0) : U32}:
  match r:
    case Inl{+e}:
      +eu = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, wp.word_bit(32n, 11n)), wp.word_bit(32n, 11n), e)
      %Equal.sym(U32, U32.and(U32{w}, Mc.F.known()), Mc.F.known(), eu) :
        {_ == Bool.pick(U32, U32.is_ne(_, 0), Mc.F.known(), 0) : U32}
      {==}
    case Inr{+e}:
      +eu = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, wp.word_bit(32n, 11n)), K.word.zero(32n), e)
      %Equal.sym(U32, U32.and(U32{w}, Mc.F.known()), 0, eu) :
        {_ == Bool.pick(U32, U32.is_ne(_, 0), Mc.F.known(), 0) : U32}
      {==}

def wp.u32_and_known(h: U32) -> {U32.and(h, Mc.F.known()) == Bool.pick(U32, U32.is_ne(U32.and(h, Mc.F.known()), 0), Mc.F.known(), 0) : U32}:
  match h:
    case U32{+w}:
      wp.u32_and_known_of(w, wp.word_and_bit(32n, 11n, w))

def wp.hdr_prj_known_of(k: Bool, r: Bk.Quan) ->
  {U32.and(Bool.pick(U32, k, Mc.F.known(), 0), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))) ==
    Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0) : U32}:
  match k r:
    case True{} Bk.Quan.Q0{}:
      {==}
    case True{} Bk.Quan.Q1{}:
      {==}
    case True{} Bk.Quan.Q2{}:
      {==}
    case False{} Bk.Quan.Q0{}:
      {==}
    case False{} Bk.Quan.Q1{}:
      {==}
    case False{} Bk.Quan.Q2{}:
      {==}

def wp.hdr_prj_known(+h: U32, +k: Bool, +r: Bk.Quan, +hk: {U32.is_ne(U32.and(h, Mc.F.known()), 0) == k : Bool}) ->
  {U32.and(U32.and(h, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))) ==
    Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0) : U32}:
  +ea = Equal.trans(U32, U32.and(h, Mc.F.known()), Bool.pick(U32, U32.is_ne(U32.and(h, Mc.F.known()), 0), Mc.F.known(), 0),
    Bool.pick(U32, k, Mc.F.known(), 0), wp.u32_and_known(h),
    Equal.cong(Bool, U32, z => Bool.pick(U32, z, Mc.F.known(), 0), U32.is_ne(U32.and(h, Mc.F.known()), 0), k, hk))
  %Equal.sym(U32, U32.and(h, Mc.F.known()), Bool.pick(U32, k, Mc.F.known(), 0), ea) :
    {U32.and(_, U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))) == Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0) : U32}
  wp.hdr_prj_known_of(k, r)

def wp.hdr_fld(r: Bk.Quan, q: Bk.Quan) ->
  {Bool.pick(U32, U32.is_eq(Mc.Img.quan(r), 1), Mc.Img.quan(q), Mc.Img.quan(r)) == Mc.Img.quan(El.Quan.fld(r, q)) : U32}:
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def wp.arg_hdr_nonstatic(ag: A.Ag) -> {U32.is_ne(U32.and(R.Arg.header(ag), Mc.F.static()), 0) == False{} : Bool}:
  match ag:
    case A.Ag{q, k, _}:
      match q k:
        case Bk.Quan.Q0{} True{}:
          {==}
        case Bk.Quan.Q0{} False{}:
          {==}
        case Bk.Quan.Q1{} True{}:
          {==}
        case Bk.Quan.Q1{} False{}:
          {==}
        case Bk.Quan.Q2{} True{}:
          {==}
        case Bk.Quan.Q2{} False{}:
          {==}


# the header of FN.walk's new argument cell (Fn.walk.prj): an arg header
def wp.hdr_eval(+Ys: Cr.Cir.State, +q: Bk.Quan, +k: Bool, +r: Bk.Quan, +a: Bk.Term, +ca: U32,
  +hg9: {Cr.Cir.eval.in(True{}, Mc.M.g(9n), Ys) == Some{Mc.Img.quan(r)} : Maybe<&2, U32>},
  +hg7: {Cr.Cir.eval.in(True{}, Mc.M.g(7n), Ys) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hg5: {Cr.Cir.eval.in(True{}, Mc.M.g(5n), Ys) == Some{ca} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(Ys, ca) == True{} : Bool},
  +hk: {U32.is_ne(U32.and(Hp.Fd(0n, Lg.St.cells(Ys), ca), Mc.F.known()), 0) == k : Bool}) ->
  {Cr.Cir.eval.in(True{},
    Mc.M.header(Mc.K.arg(), Mc.M.fld(Mc.M.g(9n), Mc.M.g(7n)),
      Mc.M.and(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(Mc.F.known())), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(9n), Mc.M.c(0))))),
    Ys) == Some{R.Arg.header(A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a})} : Maybe<&2, U32>}:
  +qr = Mc.Img.quan(r)
  +qq = Mc.Img.quan(q)
  +h0 = Hp.Fd(0n, Lg.St.cells(Ys), ca)
  +ec = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(9n), Mc.M.c(1), Ys, qr, 1, hg9, {==})
  +efld = Wk.wk.eval_pick(True{}, Mc.M.eq(Mc.M.g(9n), Mc.M.c(1)), Mc.M.g(7n), Mc.M.g(9n), Ys, U32.is_eq(qr, 1), qq, qr, ec, hg7, hg9)
  +pk = Bool.pick(U32, U32.is_eq(qr, 1), qq, qr)
  +eshl = Wk.wk.eval_op(True{}, Cr.Cir.Op.shl{}, Mc.M.fld(Mc.M.g(9n), Mc.M.g(7n)), Mc.M.c(6), Ys, pk, 6, efld, {==})
  +eor1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.c(Mc.K.arg()), Mc.M.shl(Mc.M.fld(Mc.M.g(9n), Mc.M.g(7n)), Mc.M.c(6)), Ys,
    Mc.K.arg(), Cr.Cir.op.eval(Cr.Cir.Op.shl{}, pk, 6), {==}, eshl)
  +ef0 = Wk.wk.eval_field(True{}, 0n, Mc.M.g(5n), Ys, ca, hg5, hcell)
  +eand1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(Mc.F.known()), Ys, h0, Mc.F.known(), ef0, {==})
  +ene = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(9n), Mc.M.c(0), Ys, qr, 0, hg9, {==})
  +esub = Wk.wk.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.c(0), Mc.M.ne(Mc.M.g(9n), Mc.M.c(0)), Ys, 0, Bool.to_u32(U32.is_ne(qr, 0)), {==}, ene)
  +eand2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(Mc.F.known())),
    Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(9n), Mc.M.c(0))), Ys,
    U32.and(h0, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(qr, 0))), eand1, esub)
  +eall = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(Mc.M.c(Mc.K.arg()), Mc.M.shl(Mc.M.fld(Mc.M.g(9n), Mc.M.g(7n)), Mc.M.c(6))),
    Mc.M.and(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(Mc.F.known())), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(9n), Mc.M.c(0)))), Ys,
    U32.or(Mc.K.arg(), Cr.Cir.op.eval(Cr.Cir.Op.shl{}, pk, 6)), U32.and(U32.and(h0, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(qr, 0)))),
    eor1, eand2)
  +efl = wp.hdr_fld(r, q)
  +ekn = wp.hdr_prj_known(h0, k, r, hk)
  +e2 = Equal.cong(U32, Maybe<&2, U32>,
    z => Some{U32.or(U32.or(Mc.K.arg(), U32.shln(z, 6n)), U32.and(U32.and(h0, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(qr, 0)))))},
    pk, Mc.Img.quan(El.Quan.fld(r, q)), efl)
  +e3 = Equal.cong(U32, Maybe<&2, U32>,
    z => Some{U32.or(U32.or(Mc.K.arg(), U32.shln(Mc.Img.quan(El.Quan.fld(r, q)), 6n)), z)},
    U32.and(U32.and(h0, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(qr, 0)))), Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0), ekn)
  +V1 = U32.or(U32.or(Mc.K.arg(), U32.shln(pk, 6n)), U32.and(U32.and(h0, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(qr, 0)))))
  +V2 = U32.or(U32.or(Mc.K.arg(), U32.shln(Mc.Img.quan(El.Quan.fld(r, q)), 6n)), U32.and(U32.and(h0, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(qr, 0)))))
  +V3 = U32.or(U32.or(Mc.K.arg(), U32.shln(Mc.Img.quan(El.Quan.fld(r, q)), 6n)), Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0))
  +E = Mc.M.header(Mc.K.arg(), Mc.M.fld(Mc.M.g(9n), Mc.M.g(7n)),
      Mc.M.and(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(Mc.F.known())), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(9n), Mc.M.c(0)))))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, E, Ys), Some{V1}, Some{V3}, eall,
    Equal.trans(Maybe<&2, U32>, Some{V1}, Some{V2}, Some{V3}, e2, e3))

def wp.p1(-A: Data, -B: Type, p: A & B) -> A:
  match p:
    case Tuple{+a, _}:
      a

def wp.p2(-A: Data, -B: Type, p: A & B) -> B:
  match p:
    case Tuple{_, b}:
      b

def wp.mem_ca(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>,
  +ca: U32, +q: Bk.Quan, +k: Bool, +tw: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}}) == True{} : Bool}) ->
  {K.Mem(L, ca) == True{} : Bool}:
  wp.p1({K.Mem(L, ca) == True{} : Bool},
    {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, tw) == True{} : Bool} &
    ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool} &
     ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool} &
      {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool})),
    Wk.wk.chs_con_wx_info(x, st, L, rs, fs, chs, ce, e, ca, q, k, tw, rest, hs))

# the heap after the new argument cell and the store of b into ca (logic only)
def wp.tup_h(+x: Hp.Cx, +Y0: Cr.Cir.State, +YR: List<&2, U32>, +cregs: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.Ag>, +z11: U32, +z12: U32,
  +hY: {Hp.H(x, Wk.wk.with_regs(Wk.wk.with_regs(Y0, YR), cregs), L2, Con{Hp.Rt{z11, 0n, a}, Con{Hp.Rt{z12, 0n, b}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Bk.Term.Tup{r, a, b}}, rest}}, chs}}) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(R.Make.st(Wk.wk.with_regs(Y0, YR), 10n,
    Cr.Cir.Cell{R.Arg.header(A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}), ca, z11, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, Wk.wk.with_regs(Lg.St.store(R.Make.st(Wk.wk.with_regs(Y0, YR), 10n,
      Cr.Cir.Cell{R.Arg.header(A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}), ca, z11, 0}), 2n, ca, z12), cregs),
    Con{R.Alloc.cell(Wk.wk.with_regs(Y0, YR)), L2},
    Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(Wk.wk.with_regs(Y0, YR)), ca), 0n, Bk.Term.Tup{r, a, b}}, rs}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{R.Alloc.cell(Wk.wk.with_regs(Y0, YR)),
      Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}}, chs}}) == True{} : Bool}:
  match Y0:
    case Cr.Cir.State{_, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +sw = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +ag = {A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a} : A.Ag}
      +tw = {Bk.Term.Tup{r, a, b} : Bk.Term}
      +cell = {Cr.Cir.Cell{R.Arg.header(ag), ca, z11, 0} : Cr.Cir.Cell}
      +al = R.Alloc.cell(sw)
      +wx2 = Hp.Fd(2n, cy, ca)
      +xs = {Con{A.Ag{q, k, b}, rest} : List<&2, A.Ag>}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}} : List<&2, Hp.Ch>}
      +rts1 = {Con{Hp.Rt{z11, 0n, a}, Con{Hp.Rt{z12, 0n, b}, rs}} : List<&2, Hp.Rt>}
      +hroom = Wk.wk.h_room(x, swc, L2, rts1, fs, chs1, hY)
      +hnot = wp.p1({K.Mem(L2, al) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), al) == True{} : Bool},
        Wk.wk.alloc_not_in_L(x, swc, L2, hroom))
      +hmem = wp.mem_ca(x, swc, L2, rts1, fs, chs, ce, e, ca, q, k, tw, rest, hY)
      +hne = wp.mem_ne(L2, ca, al, hmem, hnot)
      +ecomm = Wk.wk.make_store_comm(sw, 10n, cell, 2n, ca, z12, hne)
      +ha = Hp.h.rts_swap(x, swc, L2, [], Hp.Rt{z11, 0n, a}, Hp.Rt{z12, 0n, b}, rs, fs, chs1, hY)
      +hb = Hp.h.chs_swap(x, swc, L2, Con{Hp.Rt{z12, 0n, b}, Con{Hp.Rt{z11, 0n, a}, rs}}, fs, [],
        Hp.Ch{ce, e}, Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs, ha)
      +hc = Wk.wk.h_replace_head(x, swc, L2, Con{Hp.Rt{z11, 0n, a}, rs}, fs, Con{Hp.Ch{ce, e}, chs}, ca, q, k, tw, rest, z12, b, hb)
      +sts = Lg.St.store(swc, 2n, ca, z12)
      +hd = Hp.h.rts_swap(x, sts, L2, [], Hp.Rt{wx2, 0n, tw}, Hp.Rt{z11, 0n, a}, rs, fs,
        Con{Hp.Ch{ca, xs}, Con{Hp.Ch{ce, e}, chs}}, hc)
      +cst = Lg.St.store(sw, 2n, ca, z12)
      +enx = Equal.trans(U32, Lg.St.next(R.Make.st(cst, 10n, cell)), Lg.St.next(Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, z12)),
        Lg.St.next(R.Make.st(sw, 10n, cell)),
        Equal.cong(Cr.Cir.State, U32, z => Lg.St.next(z), R.Make.st(cst, 10n, cell), Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, z12),
          Equal.sym(Cr.Cir.State, Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, z12), R.Make.st(cst, 10n, cell), ecomm)),
        RP.pr.st_store_next(R.Make.st(sw, 10n, cell), 2n, ca, z12))
      +hcap2 = {(%Equal.sym(U32, Lg.St.next(R.Make.st(cst, 10n, cell)), Lg.St.next(R.Make.st(sw, 10n, cell)), enx) :
          {U32.is_le(_, 268435456) == True{} : Bool}; hcap) :
        {U32.is_le(Lg.St.next(R.Make.st(cst, 10n, cell)), 268435456) == True{} : Bool}}
      +he = Wk.wk.h_arg_in(x, cst, cregs, L2, Con{Hp.Rt{wx2, 0n, tw}, rs}, fs, Con{Hp.Ch{ce, e}, chs}, 10n, ag, z11, ca, xs, hd, hcap2)
      +hf = Hp.h.chs_swap(x, Wk.wk.with_regs(R.Make.st(cst, 10n, cell), cregs), Con{al, L2}, Con{Hp.Rt{wx2, 0n, tw}, rs}, fs, [],
        Hp.Ch{al, Con{ag, xs}}, Hp.Ch{ce, e}, chs, he)
      (%Equal.sym(Cr.Cir.State, Lg.St.store(R.Make.st(sw, 10n, cell), 2n, ca, z12), R.Make.st(cst, 10n, cell), ecomm) :
        {Hp.H(x, Wk.wk.with_regs(_, cregs), Con{al, L2}, Con{Hp.Rt{wx2, 0n, tw}, rs}, fs,
          Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, Con{ag, xs}}, chs}}) == True{} : Bool};
        hf)

def wp.state_of_regs(+S: Cr.Cir.State, +RS: List<&2, U32>,
  +hregs: {Lg.St.regs(S) == RS : List<&2, U32>}) ->
  {Wk.wk.with_regs(S, RS) == S : Cr.Cir.State}:
  %hregs : {Wk.wk.with_regs(S, _) == S : Cr.Cir.State}
  Wk.wk.with_regs_self(S)

def wp.tot_coerce(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +stmt: Cr.Cir.Stmt,
  +stA: Cr.Cir.State, +stB: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +e: {stA == stB : Cr.Cir.State}, t: Lg.Tot.go(funcs, in_func, stmt, stB, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, stmt, stA, b, Q, H):
  %Equal.sym(Cr.Cir.State, stA, stB, e) : Lg.Tot.go(funcs, in_func, stmt, _, b, Q, H)
  t

# after the dec of the old pair: the walk goes on into h (the induction hypothesis)
def wp.tup_post(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +e: List<&2, A.Ag>, +ce: U32, +al: U32, +ys2: List<&2, A.Ag>, +sc: List<&2, U32>, +tcf: U32,
  +Y2: Cr.Cir.State, +L3: List<&2, U32>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +himg2: {Hp.V.img(x, Lg.St.cells(Y2), tcf) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, Y2, tcf, 0n), h) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y2)), Lg.St.cells(Y2), tcf), x) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, List.length(&2, U32, L3)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(h)), Wk.wk.pot(ys2))), 2n+N) == True{} : Bool},
  +hhw2: {R.Hw(st0, Y2, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst2: {Nat.is_le(R.Stat(Y2), R.Stat(st0)) == True{} : Bool},
  +hfx2: {Lg.St.fixed(Y2) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout2: {Lg.St.out(Y2) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn2: {Lg.St.outn(Y2) == Lg.St.outn(st0) : U32},
  +Z: Cr.Cir.State,
  p: &L4:List<&2, U32> -> {Lg.St.regs(Z) == Lg.St.regs(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc))) : List<&2, U32>} &
      ({Hp.H(x, Wk.wk.with_regs(Z, cregs), L4, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, ys2}, chs}}) &&
        Hp.Agree(L4, Lg.St.cells(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc))), Lg.St.cells(Z)) &&
        R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(Z), Lg.St.next(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc)))) &&
        Nat.is_le(R.Stat(Z), R.Stat(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc)))) &&
        I.ImgOK.agree(x, Lg.St.cells(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc))), Lg.St.cells(Z)) == True{} : Bool} &
       ({Lg.St.fixed(Z) == Lg.St.fixed(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc))) : Lg.St.Fixed} &
        ({Lg.St.out(Z) == Lg.St.out(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc))) : List<&2, Word(8n)>} &
         {Lg.St.outn(Z) == Lg.St.outn(Wk.wk.with_regs(Y2, Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc))) : U32})))) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), Z, I.Cells.bytes(Hp.Cx.fi(x), N),
    s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, ys2), s3), Lg.No):
  (+L4, pr) = p
  (hregs, pr2) = pr
  (+hb, pr3) = pr2
  (hfxZ, pr4) = pr3
  (houtZ, houtnZ) = pr4
  +RSX = Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc)
  +cst = Wk.wk.with_regs(Y2, RSX)
  +chs2 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, ys2}, chs}} : List<&2, Hp.Ch>}
  +A1 = Hp.H(x, Wk.wk.with_regs(Z, cregs), L4, rs, fs, chs2)
  +A2 = Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(Z))
  +A3 = R.Shrunk(L4, L3)
  +A4 = U32.is_eq(Lg.St.next(Z), Lg.St.next(cst))
  +A5 = Nat.is_le(R.Stat(Z), R.Stat(cst))
  +A6 = I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(Z))
  +p5 = K.bool.and_l(A1 && A2 && A3 && A4 && A5, A6, hb)
  +p4 = K.bool.and_l(A1 && A2 && A3 && A4, A5, p5)
  +p3 = K.bool.and_l(A1 && A2 && A3, A4, p4)
  +p2 = K.bool.and_l(A1 && A2, A3, p3)
  +hs = K.bool.and_l(A1, A2, p2)
  +hshr = K.bool.and_r(A1 && A2, A3, p3)
  +hnxe = K.bool.and_r(A1 && A2 && A3, A4, p4)
  +hstZ = K.bool.and_r(A1 && A2 && A3 && A4, A5, p5)
  +himgag = K.bool.and_r(A1 && A2 && A3 && A4 && A5, A6, hb)
  +hlen4 = K.bool.and_r(R.Live.sub(L4, L3), Nat.is_le(List.length(&2, U32, L4), List.length(&2, U32, L3)), hshr)
  +ereg = Equal.trans(List<&2, U32>, Lg.St.regs(Z), Lg.St.regs(cst), RSX, hregs, Wk.wk.wr_regs(Y2, RSX))
  +eZ = wp.state_of_regs(Z, RSX, ereg)
  +enxZ = Equal.trans(U32, Lg.St.next(Z), Lg.St.next(cst), Lg.St.next(Y2), Wk.wk.u32_eq_ok(Lg.St.next(Z), Lg.St.next(cst), hnxe),
    Wk.wk.with_regs_next(Y2, RSX))
  +ecl = Wk.wk.with_regs_cells(Y2, RSX)
  +hag2 = {(%ecl : {I.ImgOK.agree(x, _, Lg.St.cells(Z)) == True{} : Bool}; himgag) :
    {I.ImgOK.agree(x, Lg.St.cells(Y2), Lg.St.cells(Z)) == True{} : Bool}}
  +hnx2 = {(%Equal.sym(U32, Lg.St.next(Z), Lg.St.next(Y2), enxZ) : {U32.is_le(Lg.St.next(Y2), _) == True{} : Bool};
    Wk.wk.u32_le_refl(Lg.St.next(Y2))) : {U32.is_le(Lg.St.next(Y2), Lg.St.next(Z)) == True{} : Bool}}
  +est = Wk.wk.with_regs_stat(Y2, RSX)
  +hstZ2 = {(%est : {Nat.is_le(R.Stat(Z), _) == True{} : Bool}; hstZ) : {Nat.is_le(R.Stat(Z), R.Stat(Y2)) == True{} : Bool}}
  +hst = Wk.wk.nat_le_trans(R.Stat(Z), R.Stat(Y2), R.Stat(st0), hstZ2, hst2)
  +hhw = Wk.wk.hw_trans(st0, Y2, Z, Hp.Cx.fi(x), N, N, N, hhw2, Wk.wk.hw_same_next(Y2, Z, Hp.Cx.fi(x), N, enxZ),
    N.le_refl(N), N.le_refl(N))
  +hfx = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Z), Lg.St.fixed(cst), Lg.St.fixed(st0), hfxZ,
    Equal.trans(Lg.St.Fixed, Lg.St.fixed(cst), Lg.St.fixed(Y2), Lg.St.fixed(st0), Wk.wk.with_regs_fixed(Y2, RSX), hfx2))
  +hout = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Z), Lg.St.out(cst), Lg.St.out(st0), houtZ,
    Equal.trans(List<&2, Word(8n)>, Lg.St.out(cst), Lg.St.out(Y2), Lg.St.out(st0), Wk.wk.with_regs_out(Y2, RSX), hout2))
  +houtn = Equal.trans(U32, Lg.St.outn(Z), Lg.St.outn(cst), Lg.St.outn(st0), houtnZ,
    Equal.trans(U32, Lg.St.outn(cst), Lg.St.outn(Y2), Lg.St.outn(st0), Wk.wk.with_regs_outn(Y2, RSX), houtn2))
  +hn = hn4(List.length(&2, U32, L4), hlen4)
  +hlt = Wk.wk.nat_lt_of_le_succ(Pg.Term.size(h), Pg.Term.size(Bk.Term.Prj{h}), N.le_refl(1n+Pg.Term.size(h)))
  +funcs = R.Funcs(extra)
  +B = I.Cells.bytes(Hp.Cx.fi(x), N)
  -Qh = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, ys2), s3) : Cr.Cir.State -> Type}
  Wk.wk.pair_t_elim({Hp.V.img(x, Lg.St.cells(Z), tcf) == True{} : Bool},
    {Hp.V.is(Hp.V.at(x, Z, tcf, 0n), h) == True{} : Bool} &
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Z)), Lg.St.cells(Z), tcf), x) == True{} : Bool},
    Lg.Tot.go(funcs, True{}, Wk.wk.floop(), Z, B, Qh, Lg.No),
    Wk.wk.img_keep(x, Y2, Z, tcf, h, h307, himg2, hat2, hwin2, hag2, hnx2),
    himgZ => pz =>
      Wk.wk.pair_t_elim({Hp.V.is(Hp.V.at(x, Z, tcf, 0n), h) == True{} : Bool},
        {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Z)), Lg.St.cells(Z), tcf), x) == True{} : Bool},
        Lg.Tot.go(funcs, True{}, Wk.wk.floop(), Z, B, Qh, Lg.No), pz,
        hatZ => hwinZ => (
          t = ih(h, hlt, Z, L4, tcf, ce, e, al, ys2, sc, hs, hsc, himgZ, hatZ, hwinZ, hn, hhw, hst, hfx, hout, houtn)
          wp.tot_coerce(funcs, True{}, Wk.wk.floop(), Z, Wk.wk.with_regs(Z, RSX), B, Qh, Lg.No,
            Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Z, RSX), Z, eZ), t))))

def wp.regs_make(S: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.regs(R.Make.st(S, r, v)) ==
    List.set(&2, U32, Lg.St.regs(S), r,
      Bool.pick(U32, U32.is_zero(Lg.St.free(S)), Lg.St.next(S), Lg.St.free(S))) : List<&2, U32>}:
  match S:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.regs(R.Make.st.of(U32.is_zero(free), s, r, v)) ==
          List.set(&2, U32, regs, r, Bool.pick(U32, U32.is_zero(free), next, free)) : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {Lg.St.regs(R.Make.st.of(_, s, r, v)) == List.set(&2, U32, regs, r, Bool.pick(U32, _, next, free)) : List<&2, U32>}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {Lg.St.regs(R.Make.st.of(_, s, r, v)) == List.set(&2, U32, regs, r, Bool.pick(U32, _, next, free)) : List<&2, U32>}
          {==}))

def wp.cell_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32,
  +hc: {Lg.St.is_cell(M, c) == True{} : Bool}) ->
  {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == True{} : Bool}:
  Equal.trans(Bool, Lg.St.is_cell(Wk.wk.with_regs(M, RS), c), Lg.St.is_cell(M, c), True{},
    Wk.wk.with_regs_is_cell(M, c, RS), hc)

# FN.walk's pair branch (Fn.walk.prj, ok = 2): the new argument cell, the
# store of b in ca, wargs and wt, the dec of the old pair, then the walk of h
def wp.tup_do(dec_fn: Wk.wk.DecSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +q: Bk.Quan, +k: Bool, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +wx: U32, +wq0: U32,
  +z8: U32, +z9: U32, +r10: U32, +z11: U32, +z12: U32, +r13: U32, +r14: U32, +r15: U32,
  +Y0: Cr.Cir.State, +L2: List<&2, U32>,
  +hY: {Hp.H(x, Wk.wk.with_regs(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0]), cregs),
    L2, Con{Hp.Rt{z11, 0n, a}, Con{Hp.Rt{z12, 0n, b}, rs}}, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Bk.Term.Tup{r, a, b}}, rest}}, chs}}) == True{} : Bool},
  +h9: {z9 == Mc.Img.quan(r) : U32},
  +hwq: {wq0 == Mc.Img.quan(q) : U32},
  +hwx: {Hp.Fd(2n, Lg.St.cells(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])), ca) == wx : U32},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himgY: {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])), tc) == True{} : Bool},
  +hatY: {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0]), tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwinY: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0]))),
    Lg.St.cells(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])), tc), x) == True{} : Bool},
  +hB: {Nat.is_le(1n+List.length(&2, U32, L2), N) == True{} : Bool},
  hn4: @+l4: Nat -> @+hl4: {Nat.is_le(l4, 1n+List.length(&2, U32, L2)) == True{} : Bool} ->
    {Nat.is_le(Nat.add(l4, Nat.add(Nat.mul(2n, Pg.Term.size(h)),
      Wk.wk.pot(Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}))), 2n+N) == True{} : Bool},
  +hhwY: {R.Hw(st0, Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0]), Hp.Cx.fi(x), N) == True{} : Bool},
  +hstY: {Nat.is_le(R.Stat(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])), R.Stat(st0)) == True{} : Bool},
  +hfxY: {Lg.St.fixed(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +houtY: {Lg.St.out(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtnY: {Lg.St.outn(Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wp.prj_do_ok(),
    Wk.wk.with_regs(Y0, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}}), s3), Lg.No), Lg.No):
  match Y0:
    case Cr.Cir.State{_, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0] : List<&2, U32>}
      +Ys = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +swc = {Cr.Cir.State{cregs, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +ag = {A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a} : A.Ag}
      +ys2 = {Con{ag, Con{A.Ag{q, k, b}, rest}} : List<&2, A.Ag>}
      +tw = {Bk.Term.Tup{r, a, b} : Bk.Term}
      +cell = {Cr.Cir.Cell{R.Arg.header(ag), ca, z11, 0} : Cr.Cir.Cell}
      +al = R.Alloc.cell(Ys)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}} : List<&2, Hp.Ch>}
      +chs2 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{al, ys2}, chs}} : List<&2, Hp.Ch>}
      +rts1 = {Con{Hp.Rt{z11, 0n, a}, Con{Hp.Rt{z12, 0n, b}, rs}} : List<&2, Hp.Rt>}
      -Qh = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), h, e, ys2), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, Qh, Lg.No) : Cr.Cir.State -> Type}
      +hroom = Wk.wk.h_room(x, swc, L2, rts1, fs, chs1, hY)
      +hfixY = Wk.wk.h_fix(x, swc, L2, rts1, fs, chs1, hY)
      +hgo = wp.hgo_ca(x, swc, L2, rts1, fs, chs, ce, e, ca, A.Ag{q, k, tw}, rest, hY)
      +hcaY = Wk.wk.chs_con_cell(x, swc, A.Ag{q, k, tw}, rest, ca, hgo)
      +hkn = Wk.wk.chs_con_kn(x, swc, A.Ag{q, k, tw}, rest, ca, hgo)
      +hown = Wk.wk.chs_con_own(x, swc, A.Ag{q, k, tw}, rest, ca, hgo)
      +hg9 = Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, z9, Mc.Img.quan(r), h9)
      +hg7 = Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, wq0, Mc.Img.quan(q), hwq)
      +hhdr = wp.hdr_eval(Ys, q, k, r, a, ca, hg9, hg7, {==}, hcaY, hkn)
      # the state after the make
      +Y1 = R.Make.st(Ys, 10n, cell)
      +YR1 = {[tc, ca, ce, nn, 0, ca, wx, wq0, z8, z9, al, z11, z12, r13, r14, r15, 0] : List<&2, U32>}
      +eY1 = wp.state_of_regs(Y1, YR1, wp.regs_make(Ys, 10n, cell))
      +hle1 = Wk.wk.make_st_next_le(x, Ys, cregs, 10n, cell, hfixY)
      +hca1 = wp.cell_wr(Y1, YR1, ca, wp.is_cell_mk(Ys, 10n, cell, ca, hle1, hcaY))
      +Y2 = Lg.St.store(Y1, 2n, ca, z12)
      +YR2 = {[tc, al, ce, nn, 0, ca, wx, wq0, z8, z9, al, z11, z12, r13, r14, r15, 0] : List<&2, U32>}
      +tcf = Hp.Fd(2n, Lg.St.cells(Y2), tc)
      +sc = {[ca, wx, wq0, z8, z9, al, z11, z12, r13, r14, r15, 0] : List<&2, U32>}
      +YR3 = Wk.wk.RS(tcf, al, ce, List.length(&2, A.Ag, e), 0, sc)
      +cst = Wk.wk.with_regs(Y2, YR3)
      # the heap
      +estore_nx = RP.pr.st_store_next(Y1, 2n, ca, z12)
      +hnx12 = {(%Equal.sym(U32, Lg.St.next(Y2), Lg.St.next(Y1), estore_nx) : {U32.is_le(Lg.St.next(Ys), _) == True{} : Bool}; hle1) :
        {U32.is_le(Lg.St.next(Ys), Lg.St.next(Y2)) == True{} : Bool}}
      +estore_out = RP.pr.st_store_out(Y1, 2n, ca, z12)
      +hag1 = wp.p2({Hp.Agree(L2, cy, Lg.St.cells(Y1)) == True{} : Bool}, {I.ImgOK.agree(x, cy, Lg.St.cells(Y1)) == True{} : Bool},
        Wk.wk.agree_make_in(x, Ys, cregs, L2, 10n, cell, hroom))
      +him_ca = Wk.wk.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), ca, Wk.wk.fix_im_lt_fi(x, swc, hfixY),
        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, Lg.St.next(swc)), hown))
      +hag12r = I.img.store(x, Lg.St.cells(Y1), ca, 2n, z12,
        K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(2n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), him_ca))
      +SET = Cr.Cir.Cells.set(Lg.St.cells(Y1), ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(Y1), ca), z12))
      +hag12 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(Y2), SET, RP.pr.st_store_cells(Y1, 2n, ca, z12)) :
          {I.ImgOK.agree(x, Lg.St.cells(Y1), _) == True{} : Bool}; hag12r) :
        {I.ImgOK.agree(x, Lg.St.cells(Y1), Lg.St.cells(Y2)) == True{} : Bool}}
      +hagY2 = Wk.wk.imgok_agree_trans(x, cy, Lg.St.cells(Y1), Lg.St.cells(Y2), hag1, hag12)
      +hw1 = Wk.wk.hw_make_in(x, Ys, cregs, L2, 10n, cell, hroom)
      +hw01 = Wk.wk.hw_trans(st0, Ys, Y1, Hp.Cx.fi(x), N, 1n+List.length(&2, U32, L2), N, hhwY, hw1, N.le_refl(N),
        N.toLe(1n+List.length(&2, U32, L2), N, hB))
      +hhw2 = Wk.wk.hw_trans(st0, Y1, Y2, Hp.Cx.fi(x), N, N, N, hw01, Wk.wk.hw_same_next(Y1, Y2, Hp.Cx.fi(x), N, estore_nx),
        N.le_refl(N), N.le_refl(N))
      +est2 = Wk.wk.stat_store_non0(Y1, 2n, ca, z12, {==}, {==})
      +hst1 = Wk.wk.stat_make_in(x, Ys, cregs, 10n, cell, hfixY, wp.arg_hdr_nonstatic(ag))
      +hst2 = {(%Equal.sym(Nat, R.Stat(Y2), R.Stat(Y1), est2) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool};
          Wk.wk.nat_le_trans(R.Stat(Y1), R.Stat(Ys), R.Stat(st0), hst1, hstY)) :
        {Nat.is_le(R.Stat(Y2), R.Stat(st0)) == True{} : Bool}}
      +hfx2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y2), Lg.St.fixed(Y1), Lg.St.fixed(st0), Lg.fixed.store(Y1, 2n, ca, z12),
        Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y1), Lg.St.fixed(Ys), Lg.St.fixed(st0), Wk.wk.make_st_fixed(Ys, 10n, cell), hfxY))
      +hout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y2), Lg.St.out(Y1), Lg.St.out(st0), estore_out,
        Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y1), Lg.St.out(Ys), Lg.St.out(st0), Wk.wk.make_st_out(Ys, 10n, cell), houtY))
      +houtn2 = Equal.trans(U32, Lg.St.outn(Y2), Lg.St.outn(Y1), Lg.St.outn(st0), RP.pr.st_store_outn(Y1, 2n, ca, z12),
        Equal.trans(U32, Lg.St.outn(Y1), Lg.St.outn(Ys), Lg.St.outn(st0), Wk.wk.make_st_outn(Ys, 10n, cell), houtnY))
      -IMT = {Hp.V.img(x, Lg.St.cells(Y2), tc) == True{} : Bool}
      -ATT = {Hp.V.is(Hp.V.at(x, Y2, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool}
      -WNT = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y2)), Lg.St.cells(Y2), tc), x) == True{} : Bool}
      +himgT = wp.p1(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y2, tc, Bk.Term.Prj{h}, h307, himgY, hatY, hwinY, hagY2, hnx12))
      +hatT = wp.p1(ATT, WNT, wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y2, tc, Bk.Term.Prj{h}, h307, himgY, hatY, hwinY, hagY2, hnx12)))
      +hwinT = wp.p2(ATT, WNT, wp.p2(IMT, ATT & WNT, Wk.wk.img_keep(x, Ys, Y2, tc, Bk.Term.Prj{h}, h307, himgY, hatY, hwinY, hagY2, hnx12)))
      +etg = Wk.wk.tag_of(x, Y2, tc, Bk.Term.Prj{h}, 11, {==}, hatT, {==})
      +hbit = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(Y2), tc), 11, etg) :
          {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(Y2), tc)), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(Y2), tc), 11, etg) :
          {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(Lg.St.cells(Y2), tc), Mc.T.con()) == False{} : Bool}}
      -IMF = {Hp.V.img(x, Lg.St.cells(Y2), tcf) == True{} : Bool}
      -ATF = {Hp.V.is(Hp.V.at(x, Y2, tcf, 0n), h) == True{} : Bool}
      -WNF = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Y2)), Lg.St.cells(Y2), tcf), x) == True{} : Bool}
      +himgf = wp.p1(IMF, ATF & WNF, Wk.wk.img_child_2(x, Y2, tc, Bk.Term.Prj{h}, h, h307, himgT, hatT, hwinT, hbit, hncon, {==}))
      +hatf = wp.p1(ATF, WNF, wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, Y2, tc, Bk.Term.Prj{h}, h, h307, himgT, hatT, hwinT, hbit, hncon, {==})))
      +hwinf = wp.p2(ATF, WNF, wp.p2(IMF, ATF & WNF, Wk.wk.img_child_2(x, Y2, tc, Bk.Term.Prj{h}, h, h307, himgT, hatT, hwinT, hbit, hncon, {==})))
      -QD = {st2 => &L4:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
        ({Hp.H(x, Wk.wk.with_regs(st2, cregs), L4, rs, fs, chs2) && Hp.Agree(L4, Lg.St.cells(cst), Lg.St.cells(st2)) &&
          R.Shrunk(L4, Con{al, L2}) && U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
          I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
         ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
          ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32}))) :
        Cr.Cir.State -> Type}
      -Qm = {s1 => Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_st2(), wp.prj_set110(), wp.prj_set0f(), wp.prj_dec6()]), s1, B, K, Lg.No) :
        Cr.Cir.State -> Type}
      +HDR = Mc.M.header(Mc.K.arg(), Mc.M.fld(Mc.M.g(9n), Mc.M.g(7n)),
        Mc.M.and(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(Mc.F.known())), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(9n), Mc.M.c(0)))))
      +hsc = {{==} : {List.length(&2, U32, sc) == 12n : Nat}}
      tm = Wk.wk.make4_in(funcs, True{}, x, Ys, cregs, L2, 10n, HDR, Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0),
        R.Arg.header(ag), ca, z11, 0, Qm, hroom, {==}, hhdr, {==}, {==}, {==},
        hcap => (
          +hsY2 = wp.tup_h(x, Ys, YR, cregs, L2, rs, fs, chs, ce, e, ca, q, k, r, a, b, rest, z11, z12, hY, hcap)
          +hsY2w = {(%hwx : {Hp.H(x, Wk.wk.with_regs(Y2, cregs), Con{al, L2}, Con{Hp.Rt{_, 0n, tw}, rs}, fs, chs2) == True{} : Bool}; hsY2) :
            {Hp.H(x, Wk.wk.with_regs(Y2, cregs), Con{al, L2}, Con{Hp.Rt{wx, 0n, tw}, rs}, fs, chs2) == True{} : Bool}}
          +hsdec = {(%Equal.sym(Cr.Cir.State, Wk.wk.with_regs(cst, cregs), Wk.wk.with_regs(Y2, cregs), Wk.wk.with_regs_idem(Y2, YR3, cregs)) :
              {Hp.H(x, _, Con{al, L2}, Con{Hp.Rt{wx, 0n, tw}, rs}, fs, chs2) == True{} : Bool}; hsY2w) :
            {Hp.H(x, Wk.wk.with_regs(cst, cregs), Con{al, L2}, Con{Hp.Rt{wx, 0n, tw}, rs}, fs, chs2) == True{} : Bool}}
          +hr6 = {Wk.wk.wr_reg(Y2, YR3, 6n) : {Lg.Reg(cst, 6n) == Some{wx} : Maybe<&2, U32>}}
          +hic_tc = Wk.wk.hic(x, Y2, cregs, Con{al, L2}, Con{Hp.Rt{wx, 0n, tw}, rs}, fs, chs2, tc, hsY2w, himgT)
          +eqc = Wk.wk.with_regs_cells(Y2, YR2)
          +he0r = Wk.wk.eval_field(True{}, 2n, Mc.M.g(0n), Wk.wk.with_regs(Y2, YR2), tc, Wk.wk.wr_g(True{}, Y2, YR2, 0n),
            wp.cell_wr(Y2, YR2, tc, hic_tc))
          +he0 = {(%eqc : {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), Wk.wk.with_regs(Y2, YR2)) == Some{Hp.Fd(2n, _, tc)} : Maybe<&2, U32>}; he0r) :
            {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), Wk.wk.with_regs(Y2, YR2)) == Some{tcf} : Maybe<&2, U32>}}
          tdec = Wk.wk.dec_in(dec_fn, extra, x, cst, cregs, Con{al, L2}, rs, fs, chs2, 6n, wx, 0n, tw, B, hsdec, hr6)
          t5 = Lg.tot.wk.go(funcs, True{}, wp.prj_dec6(), cst, B, B, QD, K, Lg.No, Lg.No, Wk.wk.nat_le_refl(B),
            Z => pz => wp.tup_post(extra, x, cregs, rs, fs, chs, st0, N, h, ih, e, ce, al, ys2, sc, tcf, Y2, Con{al, L2},
              h307, hsc, himgf, hatf, hwinf, hn4, hhw2, hst2, hfx2, hout2, houtn2, Z, pz),
            k0 => y => hh => hh, tdec)
          t4 = wp.tot_then_nop(funcs, True{}, wp.prj_dec6(), cst, B, K, t5)
          t3 = wp.set_seq_wr(funcs, True{}, 0n, Mc.M.f(2n, Mc.M.g(0n)), Mc.M.do([wp.prj_dec6()]), Y2, YR2, B, K, tcf, he0, {==}, t4)
          t2 = wp.set_seq_wr(funcs, True{}, 1n, Mc.M.g(10n), Mc.M.do([wp.prj_set0f(), wp.prj_dec6()]), Y2, YR1, B, K, al,
            Wk.wk.wr_g(True{}, Y2, YR1, 10n), {==}, t3)
          t1 = wp.store_seq_wr(funcs, Y1, YR1, 2n, Mc.M.g(5n), Mc.M.g(12n), Mc.M.do([wp.prj_set110(), wp.prj_set0f(), wp.prj_dec6()]),
            B, K, ca, z12, Wk.wk.wr_g(True{}, Y1, YR1, 5n), Wk.wk.wr_g(True{}, Y1, YR1, 12n), hca1, t2)
          wp.tot_coerce(funcs, True{}, Mc.M.do([wp.prj_st2(), wp.prj_set110(), wp.prj_set0f(), wp.prj_dec6()]), Y1,
            Wk.wk.with_regs(Y1, YR1), B, K, Lg.No, Equal.sym(Cr.Cir.State, Wk.wk.with_regs(Y1, YR1), Y1, eY1), t1)))
      tm2 = Lg.tot.wk.go(funcs, True{}, wp.prj_make(), Ys, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L2)), B, Qm, Qm,
        Lg.No, Lg.No, wp.bytes_le(Hp.Cx.fi(x), 1n+List.length(&2, U32, L2), N, hB), y => qq => qq, k0 => y => hh => hh, tm)
      Lg.tot.seq.go(funcs, True{}, wp.prj_make(), Mc.M.do([wp.prj_st2(), wp.prj_set110(), wp.prj_set0f(), wp.prj_dec6()]),
        Ys, B, K, Lg.No, tm2)
# a pair: ok is 2; the new argument cell, then the walk goes on into h
def wp.au_tup(dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32,
  +hs: {wp.HS(x, M, cregs, L, rs, fs, chs, ce, e, ca, q, k, Bk.Term.Tup{r, a, b}, rest) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {wp.HN(L, h, q, k, Bk.Term.Tup{r, a, b}, rest, N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +z8: U32, +z9: U32, +z11: U32, +z12: U32, Yb: Cr.Cir.State, +L2: List<&2, U32>,
  +hq: {wp.UQ(x, cregs, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, Bk.Term.Tup{r, a, b}}, rest}}, chs}}, Bk.Term.Tup{r, a, b},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0]),
    L, Wk.wk.with_regs(Yb, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), z8, z9, r10, z11, z12, r13, r14, r15, 0]), L2) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0])), Lg.St.next(Yb)) == True{} : Bool},
  +ew: {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, Bk.Term.Tup{r, a, b}}, rest}) ==
    A.AM.walk.if(El.Quan.live(q), A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})) : A.AW}) ->
  wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, Bk.Term.Tup{r, a, b}, rest,
    Wk.wk.with_regs(Yb, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), z8, z9, r10, z11, z12, r13, r14, r15, 0])):
  match Yb:
    case Cr.Cir.State{_, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, Lg.St.cells(M), ca)
      +wq0 = Hp.Qn(Lg.St.cells(M), ca)
      +Y0 = {[tc, ca, ce, nn, 0, ca, wx, wq0, r8, r9, r10, r11, r12, r13, r14, r15, 0] : List<&2, U32>}
      +YR = {[tc, ca, ce, nn, 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0] : List<&2, U32>}
      +Y = {Cr.Cir.State{YR, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +S = Wk.wk.with_regs(M, Y0)
      +tw = {Bk.Term.Tup{r, a, b} : Bk.Term}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}} : List<&2, Hp.Ch>}
      +ys = {Con{A.Ag{q, k, tw}, rest} : List<&2, A.Ag>}
      +ag = {A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a} : A.Ag}
      +ys2 = {Con{ag, Con{A.Ag{q, k, b}, rest}} : List<&2, A.Ag>}
      +funcs = R.Funcs(extra)
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +W = A.AM.walk(Hp.Cx.ds(x), h, e, ys2)
      +MC = Wk.wk.with_regs(M, cregs)
      +hfixM = Wk.wk.h_fix(x, MC, L, rs, fs, chs1, hs)
      +h307 = Wk.wk.imgok_im_ge(x, Lg.St.cells(MC), Wk.wk.fix_imgok(x, MC, hfixM))
      +hgoM = wp.hgo_ca(x, MC, L, rs, fs, chs, ce, e, ca, A.Ag{q, k, tw}, rest, hs)
      +eqn0 = Wk.wk.chs_con_qn(x, MC, A.Ag{q, k, tw}, rest, ca, hgoM)
      +hwq = {(%Wk.wk.with_regs_cells(M, cregs) : {Hp.Qn(_, ca) == Mc.Img.quan(q) : U32}; eqn0) : {wq0 == Mc.Img.quan(q) : U32}}
      +hzq = {(%hwq : {U32.is_zero(_) == False{} : Bool}; hzF) : {U32.is_zero(Mc.Img.quan(q)) == False{} : Bool}}
      +hlive = wp.live_of(q, hzq)
      +hmemL = wp.mem_ca(x, MC, L, rs, fs, chs, ce, e, ca, q, k, tw, rest, hs)
      +ecS = Wk.wk.with_regs_cells(M, Y0)
      +hn2 = {hn : {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, 1n+Pg.Term.size(h)), Wk.wk.pot_fst(a))), 2n+N) == True{} : Bool}}
      +c = R.Unpack.cost_fst(a)
      +hcp = wp.cost_pot(a)
      +hB0 = wp.tup_arith_n(List.length(&2, U32, L), Pg.Term.size(h), c, Wk.wk.pot_tm(a), Wk.wk.pot_fst(a), N, hn2, hcp, Wk.wk.size_pos(h))
      +hcL = Wk.wk.nat_le_trans(Nat.add(c, List.length(&2, U32, L)), 1n+Nat.add(c, List.length(&2, U32, L)), N,
        Wk.wk.fromT(Nat.is_le(Nat.add(c, List.length(&2, U32, L)), 1n+Nat.add(c, List.length(&2, U32, L))),
          N.le_succ(Nat.add(c, List.length(&2, U32, L)), Nat.add(c, List.length(&2, U32, L)), N.le_refl(Nat.add(c, List.length(&2, U32, L))))),
        hB0)
      -Qh = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, W, s3) : Cr.Cir.State -> Type}
      -K2 = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, Qh, Lg.No) : Cr.Cir.State -> Type}
      wp.uq_elim(x, cregs, rs, fs, chs1, tw, S, L, Y, L2,
        wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, tw, rest, Y), hq,
        h1 => h2 => h3 => h4 => h5 => h6 => h7 => (
          +hz8 = K.bool.and_l(U32.is_eq(z8, 2), U32.is_eq(z9, Mc.Img.quan(r)), h1)
          +ez8 = Wk.wk.u32_eq_ok(z8, 2, hz8)
          +h9 = Wk.wk.u32_eq_ok(z9, Mc.Img.quan(r), K.bool.and_r(U32.is_eq(z8, 2), U32.is_eq(z9, Mc.Img.quan(r)), h1))
          +hev0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(8n), Mc.M.c(2), Y, z8, 2, Wk.wk.wr_g(True{}, Y, YR, 8n), {==})
          +hev = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(8n), Mc.M.c(2)), Y),
            Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, z8, 2)}, Some{1}, hev0,
            Equal.cong(U32, Maybe<&2, U32>, z => Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, z, 2)}, z8, 2, ez8))
          +hagL0 = K.bool.and_l(Hp.Agree(L, Lg.St.cells(S), cy), R.Same(S, Y, [8n, 9n, 11n, 12n]), h3)
          +hsame = K.bool.and_r(Hp.Agree(L, Lg.St.cells(S), cy), R.Same(S, Y, [8n, 9n, 11n, 12n]), h3)
          +hagL = {(%ecS : {Hp.Agree(L, _, cy) == True{} : Bool}; hagL0) : {Hp.Agree(L, Lg.St.cells(M), cy) == True{} : Bool}}
          +hsm = Wk.wk.agree_mem(L, Lg.St.cells(M), cy, ca, hagL, hmemL)
          +E0 = U32.is_eq(Hp.Fd(0n, cy, ca), Hp.Fd(0n, Lg.St.cells(M), ca))
          +E2 = U32.is_eq(Hp.Fd(2n, cy, ca), Hp.Fd(2n, Lg.St.cells(M), ca))
          +E3 = U32.is_eq(Hp.Fd(3n, cy, ca), Hp.Fd(3n, Lg.St.cells(M), ca))
          +hwx = Wk.wk.u32_eq_ok(Hp.Fd(2n, cy, ca), wx, K.bool.and_r(E0, E2, K.bool.and_l(E0 && E2, E3, hsm)))
          +hag7 = {(%ecS : {I.ImgOK.agree(x, _, cy) == True{} : Bool}; h7) : {I.ImgOK.agree(x, Lg.St.cells(M), cy) == True{} : Bool}}
          +hnxM = {(%Wk.wk.with_regs_next(M, Y0) : {U32.is_le(_, ny) == True{} : Bool}; hnx) : {U32.is_le(Lg.St.next(M), ny) == True{} : Bool}}
          -IMY = {Hp.V.img(x, cy, tc) == True{} : Bool}
          -ATY = {Hp.V.is(Hp.V.at(x, Y, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool}
          -WNY = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(ny), cy, tc), x) == True{} : Bool}
          +himgY = wp.p1(IMY, ATY & WNY, Wk.wk.img_keep(x, M, Y, tc, Bk.Term.Prj{h}, h307, himg, hat, hwin, hag7, hnxM))
          +hatY = wp.p1(ATY, WNY, wp.p2(IMY, ATY & WNY, Wk.wk.img_keep(x, M, Y, tc, Bk.Term.Prj{h}, h307, himg, hat, hwin, hag7, hnxM)))
          +hwinY = wp.p2(ATY, WNY, wp.p2(IMY, ATY & WNY, Wk.wk.img_keep(x, M, Y, tc, Bk.Term.Prj{h}, h307, himg, hat, hwin, hag7, hnxM)))
          +hB = Wk.wk.nat_le_trans(1n+List.length(&2, U32, L2), 1n+Nat.add(c, List.length(&2, U32, L)), N, h4, hB0)
          +hhwY = Wk.wk.hw_trans(st0, S, Y, Hp.Cx.fi(x), N, Nat.add(c, List.length(&2, U32, L)), N,
            wp.hw_wr(M, Y0, st0, Hp.Cx.fi(x), N, hhw), h5, N.le_refl(N), N.toLe(Nat.add(c, List.length(&2, U32, L)), N, hcL))
          +hstY = Wk.wk.nat_le_trans(R.Stat(Y), R.Stat(S), R.Stat(st0), h6, wp.stat_wr(M, Y0, st0, hst))
          +hfxY = Equal.trans(Lg.St.Fixed, Lg.St.fixed(Y), Lg.St.fixed(S), Lg.St.fixed(st0),
            Wk.wk.same_fixed(S, Y, [8n, 9n, 11n, 12n], hsame), wp.fixed_wr(M, Y0, st0, hfx))
          +houtY = Equal.trans(List<&2, Word(8n)>, Lg.St.out(Y), Lg.St.out(S), Lg.St.out(st0),
            Wk.wk.same_out(S, Y, [8n, 9n, 11n, 12n], hsame), wp.out_wr(M, Y0, st0, hout))
          +houtnY = Equal.trans(U32, Lg.St.outn(Y), Lg.St.outn(S), Lg.St.outn(st0),
            Wk.wk.same_outn(S, Y, [8n, 9n, 11n, 12n], hsame), wp.outn_wr(M, Y0, st0, houtn))
          tdo = wp.tup_do(dec_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, q, k, r, a, b, rest, ca, tc, ce, e, wx, wq0,
            z8, z9, r10, z11, z12, r13, r14, r15, Y, L2, h2, h9, hwq, hwx, h307, himgY, hatY, hwinY, hB,
            l4 => hl4 => wp.tup_arith(List.length(&2, U32, L), l4, Pg.Term.size(h), c, Wk.wk.pot_tm(a), Wk.wk.pot_fst(a), N, hn2, hcp,
              Wk.wk.nat_le_trans(l4, 1n+List.length(&2, U32, L2), 1n+Nat.add(c, List.length(&2, U32, L)), hl4, h4)),
            hhwY, hstY, hfxY, houtY, houtnY)
          (%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, ys), A.AM.walk.if(El.Quan.live(q), W), ew) :
            Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_if_ok()]), Y, B,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, s3), Lg.No), Lg.No);
          (%Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
            Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_if_ok()]), Y, B,
              s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk.if(_, W), s3), Lg.No), Lg.No);
          wp.tot_then_nop(funcs, True{}, wp.prj_if_ok(), Y, B, K2,
            Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(8n), Mc.M.c(2)), wp.prj_do_ok(), wp.prj_set43(), Y, B, K2, Lg.No,
              1, hev, {==}, tdo))))))

def wp.PT(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  +q: Bk.Quan, +k: Bool, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +ce: U32, +e: List<&2, A.Ag>, +S: Cr.Cir.State, +Y: Cr.Cir.State, +L2: List<&2, U32>,
  +t: Bk.Term) -> Type:
  {wp.HS(x, M, cregs, L, rs, fs, chs, ce, e, ca, q, k, t, rest) == True{} : Bool} ->
  {wp.HN(L, h, q, k, t, rest, N) == True{} : Bool} ->
  {wp.UQ(x, cregs, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, t}, rest}}, chs}}, t, S, L, Y, L2) == True{} : Bool} ->
  {A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, t}, rest}) ==
    A.AM.walk.if(El.Quan.live(q), A.AM.walk(Hp.Cx.ds(x), h, e, Con{A.Ag{El.Quan.fld(r, q), k && El.Quan.live(r), a}, Con{A.Ag{q, k, b}, rest}})) : A.AW} ->
  wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, t, rest, Y)

# after FN.unpack_pair, with the registers known: a pair or not
def wp.au2(dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32,
  +hs: {wp.HS(x, M, cregs, L, rs, fs, chs, ce, e, ca, q, k, ax, rest) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {wp.HN(L, h, q, k, ax, rest, N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +z8: U32, +z9: U32, +z11: U32, +z12: U32, +Yb: Cr.Cir.State, +L2: List<&2, U32>,
  +hq: {wp.UQ(x, cregs, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, ax,
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0]),
    L, Wk.wk.with_regs(Yb, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), z8, z9, r10, z11, z12, r13, r14, r15, 0]), L2) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0])), Lg.St.next(Yb)) == True{} : Bool}) ->
  wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest,
    Wk.wk.with_regs(Yb, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), z8, z9, r10, z11, z12, r13, r14, r15, 0])):
  +nn = U32.from_nat(List.length(&2, A.Ag, e))
  +wx = Hp.Fd(2n, Lg.St.cells(M), ca)
  +wq0 = Hp.Qn(Lg.St.cells(M), ca)
  +S = Wk.wk.with_regs(M, [tc, ca, ce, nn, 0, ca, wx, wq0, r8, r9, r10, r11, r12, r13, r14, r15, 0])
  +Y = Wk.wk.with_regs(Yb, [tc, ca, ce, nn, 0, ca, wx, wq0, z8, z9, r10, z11, z12, r13, r14, r15, 0])
  wp.case_tup2(Hp.Cx.ds(x), h, e, q, k, ax, rest, z8, z9, z11, z12, rs,
    wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest, Y),
    r => a => b => eq => ew => (
      fn = {(%Equal.sym(Bk.Term, ax, Bk.Term.Tup{r, a, b}, eq) :
          wp.PT(extra, x, cregs, rs, fs, chs, st0, N, h, q, k, r, a, b, rest, ca, M, L, ce, e, S, Y, L2, _);
          hs2 => hn2 => hq2 => ew2 => wp.au_tup(dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, r, a, b, rest, ca,
            M, L, tc, ce, e, r8, r9, r10, r11, r12, r13, r14, r15, hs2, himg, hat, hwin, hn2, hhw, hst, hfx, hout, houtn, hzF,
            z8, z9, z11, z12, Yb, L2, hq2, hnx, ew2)) :
        wp.PT(extra, x, cregs, rs, fs, chs, st0, N, h, q, k, r, a, b, rest, ca, M, L, ce, e, S, Y, L2, ax)}
      fn(hs, hn, hq, ew)),
    ew => eres => erts => ecost =>
      wp.au_none(extra, x, cregs, rs, fs, chs, st0, N, h, q, k, ax, rest, ca, M, L, tc, ce, e,
        r8, r9, r10, r11, r12, r13, r14, r15, hn, hhw, hst, hfx, hout, houtn, z8, z9, z11, z12, Yb, L2, hq, ew, eres, erts, ecost))

# the end of the general path: after FN.unpack_pair
def wp.after_unpack(dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32,
  +hs: {wp.HS(x, M, cregs, L, rs, fs, chs, ce, e, ca, q, k, ax, rest) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {wp.HN(L, h, q, k, ax, rest, N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  y: Cr.Cir.State,
  qu: &L2:List<&2, U32> -> {wp.UQ(x, cregs, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, ax,
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0]),
    L, y, L2) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0])), Lg.St.next(y)) == True{} : Bool}) ->
  wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest, y):
  match M y:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}
         Cr.Cir.State{+ry, +cy, +fy, +ny, +fiy, +imy, +py, +ly, +iny, +oy, +ony}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +Yb = {Cr.Cir.State{ry, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony} : Cr.Cir.State}
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wx = Hp.Fd(2n, cells, ca)
      +wq0 = Hp.Qn(cells, ca)
      +Y0 = {[tc, ca, ce, nn, 0, ca, wx, wq0, r8, r9, r10, r11, r12, r13, r14, r15, 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(s, Y0)
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +ws = {[8n, 9n, 11n, 12n] : List<&2, Nat>}
      wk_sig = Wk.wk.sig_data_elim(List<&2, U32>, L2 => {wp.UQ(x, cregs, rs, fs, chs1, ax, S, L, Yb, L2) == True{} : Bool},
        wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest, Yb), qu, L2 => hq =>
          wp.uq_elim(x, cregs, rs, fs, chs1, ax, S, L, Yb, L2,
            wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest, Yb), hq,
            h1 => h2 => h3 => h4 => h5 => h6 => h7 => (
              +hsame = K.bool.and_r(Hp.Agree(L, cells, cy), R.Same(S, Yb, ws), h3)
              +hkr = Wk.wk.same_regs(S, Yb, ws, hsame)
              fn = wp.regs_k(Y0, ry, ws,
                l => ({wp.UQ(x, cregs, rs, fs, chs1, ax, S, L, Cr.Cir.State{l, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony}, L2) == True{} : Bool} ->
                  wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest, Cr.Cir.State{l, cy, fy, ny, fiy, imy, py, ly, iny, oy, ony})),
                hkr,
                hq2 => wp.au2(dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, s, L, tc, ce, e,
                  r8, r9, r10, r11, r12, r13, r14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF,
                  wp.lhd(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(ry)))))))), r8),
                  wp.lhd(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(ry))))))))), r9),
                  wp.lhd(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(ry))))))))))), r11),
                  wp.lhd(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(wp.ltl(ry)))))))))))), r12),
                  Yb, L2, hq2, hnx))
              fn(hq))))
      wk_sig

# FN.unpack_pair's end, with the frame: next does not go back
def wp.after_frame(dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32,
  +hs: {wp.HS(x, M, cregs, L, rs, fs, chs, ce, e, ca, q, k, ax, rest) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {wp.HN(L, h, q, k, ax, rest, N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +y: Cr.Cir.State,
  p: (&L2:List<&2, U32> -> {wp.UQ(x, cregs, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, ax,
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0]),
    L, y, L2) == True{} : Bool}) &
    ({Lg.St.kept(Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0]),
      y, Lg.Cir.writes(wp.prj_call_u())) == True{} : Bool} &
     {Lg.St.fixed(y) == Lg.St.fixed(Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0])) : Lg.St.Fixed})) ->
  wp.GOAL(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest, y):
  (qu, pk) = p
  (+hk, _) = pk
  +S = Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0])
  +hnx = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(S), Lg.St.regs(y), [8n, 9n, 11n, 12n], 0n), U32.is_le(Lg.St.next(S), Lg.St.next(y)), hk)
  wp.after_unpack(dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e,
    r8, r9, r10, r11, r12, r13, r14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, y, qu, hnx)

def wp.prj_general(unpack_fn: wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +r8: U32, +r9: U32, +r10: U32, +r11: U32, +r12: U32, +r13: U32, +r14: U32, +r15: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([wp.prj_when_u()]),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), r8, r9, r10, r11, r12, r13, r14, r15, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wq0 = Hp.Qn(cells, ca)
      +wx = Hp.Fd(2n, cells, ca)
      +Y0 = {[tc, ca, ce, nn, 0, ca, wx, wq0, r8, r9, r10, r11, r12, r13, r14, r15, 0] : List<&2, U32>}
      +S = Wk.wk.with_regs(s, Y0)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -KU = {y => Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_if_ok()]), y, b, K, Lg.No) : Cr.Cir.State -> Type}
      -QU = {st2 => &L2:List<&2, U32> -> {R.Unpack.res(Lg.St.reg(st2, 8n), Lg.St.reg(st2, 9n), ax) &&
      Hp.H(x, R.Regs.with(st2, cregs), L2, R.Unpack.rts(ax, Lg.St.reg(st2, 11n), Lg.St.reg(st2, 12n), rs), fs,
        Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) &&
      R.Kept(S, st2, L, [8n, 9n, 11n, 12n]) && Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L))) &&
      R.Hw(S, st2, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L))) && Nat.is_le(R.Stat(st2), R.Stat(S)) &&
      I.ImgOK.agree(x, Lg.St.cells(S), Lg.St.cells(st2)) == True{} : Bool} : Cr.Cir.State -> Type}
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +st_h = {Wk.wk.with_regs(s, cregs) : Cr.Cir.State}
      +hnU = wp.wx_hn_of(x, st_h, L, ca, ax, Wk.wk.chs_con_wx_info(x, st_h, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs))
      +bu = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L)))
      +hcost = wp.arith_cost(List.length(&2, U32, L), Pg.Term.size(h), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), N, R.Unpack.cost(ax),
        hn, Wk.wk.size_pos(h), wp.ucost_le(ax))
      +hbu = wp.bytes_le(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(ax), List.length(&2, U32, L)), N, hcost)
      tU0 = unpack_fn(extra, True{}, x, S, cregs, L, rs, fs, chs1, 6n, 8n, 9n, 11n, 12n, wx, ax, hs, {==}, hnU, {==}, hb)
      tU = Lg.tot.frame.go(funcs, True{}, wp.prj_call_u(), S, bu, QU, Lg.No, tU0)
      tw = Lg.tot.wk.go(funcs, True{}, wp.prj_call_u(), S, bu, b,
        st2 => QU(st2) & ({Lg.St.kept(S, st2, Lg.Cir.writes(wp.prj_call_u())) == True{} : Bool} & {Lg.St.fixed(st2) == Lg.St.fixed(S) : Lg.St.Fixed}),
        KU, Lg.No, Lg.No, hbu,
        y => p => wp.after_frame(dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, s, L, tc, ce, e, r8, r9, r10, r11, r12, r13, r14, r15, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, y, p),
        k0 => y => hh => hh, tU)
      tseq = Lg.tot.seq.go(funcs, True{}, wp.prj_call_u(), Mc.M.do([wp.prj_if_ok()]), S, b, K, Lg.No, tw)
      +he16 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(16n), Mc.M.c(0), S, 0, 0, Wk.wk.wr_g(True{}, s, Y0, 16n), {==})
      twhen = Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(16n), Mc.M.c(0)), wp.prj_do_u(), Cr.Cir.Stmt.nop{}, S, b, K, Lg.No,
        1, he16, {==}, tseq)
      wp.tot_then_nop(funcs, True{}, wp.prj_when_u(), S, b, K, twhen)

# the fast path of a T.con value (Fn.walk.prj.con): a step, or register 16 stays 0

# the fast path of a T.nat value (Fn.walk.prj.nat): a step, or register 16 stays 0

# the fast path of a T.word value (Fn.walk.prj.word): a step, or register 16 stays 0

# the live branch (wq != 0): the fast paths of a T.con, T.nat or T.word
# value, else the general path (FN.unpack_pair)
# the tag dispatch of the live branch: the fast paths, else the general path
# the fast paths, given by walk_go (their proofs import this file)
def wp.FastCon() -> Type:
  wp.UnpackSpec() ->
  Wk.wk.DecSpec() ->
  Wk.wk.RelSpec() ->
  @+extra: List<&2, Cr.Cir.Func> ->
  @+x: Hp.Cx ->
  @+cregs: List<&2, U32> ->
  @+rs: List<&2, Hp.Rt> ->
  @+fs: List<&2, A.AF> ->
  @+chs: List<&2, Hp.Ch> ->
  @+st0: Cr.Cir.State ->
  @+N: Nat ->
  @+h: Bk.Term ->
  Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}) ->
  @+hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool} ->
  @+q: Bk.Quan ->
  @+k: Bool ->
  @+ax: Bk.Term ->
  @+rest: List<&2, A.Ag> ->
  @+ca: U32 ->
  @+M: Cr.Cir.State ->
  @+L: List<&2, U32> ->
  @+tc: U32 ->
  @+ce: U32 ->
  @+e: List<&2, A.Ag> ->
  @+b8: U32 ->
  @+b9: U32 ->
  @+b10: U32 ->
  @+b11: U32 ->
  @+b12: U32 ->
  @+b13: U32 ->
  @+b14: U32 ->
  @+hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool} ->
  @+himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool} ->
  @+hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool} ->
  @+hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool} ->
  @+hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool} ->
  @+hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool} ->
  @+hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool} ->
  @+hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed} ->
  @+hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>} ->
  @+houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32} ->
  @+hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool} ->
  @+htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32} ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj.con(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No)

def wp.FastNat() -> Type:
  wp.UnpackSpec() ->
  Wk.wk.DecSpec() ->
  Wk.wk.RelSpec() ->
  @+extra: List<&2, Cr.Cir.Func> ->
  @+x: Hp.Cx ->
  @+cregs: List<&2, U32> ->
  @+rs: List<&2, Hp.Rt> ->
  @+fs: List<&2, A.AF> ->
  @+chs: List<&2, Hp.Ch> ->
  @+st0: Cr.Cir.State ->
  @+N: Nat ->
  @+h: Bk.Term ->
  Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}) ->
  @+hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool} ->
  @+q: Bk.Quan ->
  @+k: Bool ->
  @+ax: Bk.Term ->
  @+rest: List<&2, A.Ag> ->
  @+ca: U32 ->
  @+M: Cr.Cir.State ->
  @+L: List<&2, U32> ->
  @+tc: U32 ->
  @+ce: U32 ->
  @+e: List<&2, A.Ag> ->
  @+b8: U32 ->
  @+b9: U32 ->
  @+b10: U32 ->
  @+b11: U32 ->
  @+b12: U32 ->
  @+b13: U32 ->
  @+b14: U32 ->
  @+hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool} ->
  @+himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool} ->
  @+hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool} ->
  @+hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool} ->
  @+hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool} ->
  @+hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool} ->
  @+hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool} ->
  @+hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed} ->
  @+hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>} ->
  @+houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32} ->
  @+hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool} ->
  @+htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 21 : U32} ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj.nat(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No)

def wp.FastWord() -> Type:
  wp.UnpackSpec() ->
  Wk.wk.DecSpec() ->
  Wk.wk.RelSpec() ->
  @+extra: List<&2, Cr.Cir.Func> ->
  @+x: Hp.Cx ->
  @+cregs: List<&2, U32> ->
  @+rs: List<&2, Hp.Rt> ->
  @+fs: List<&2, A.AF> ->
  @+chs: List<&2, Hp.Ch> ->
  @+st0: Cr.Cir.State ->
  @+N: Nat ->
  @+h: Bk.Term ->
  Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}) ->
  @+hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool} ->
  @+q: Bk.Quan ->
  @+k: Bool ->
  @+ax: Bk.Term ->
  @+rest: List<&2, A.Ag> ->
  @+ca: U32 ->
  @+M: Cr.Cir.State ->
  @+L: List<&2, U32> ->
  @+tc: U32 ->
  @+ce: U32 ->
  @+e: List<&2, A.Ag> ->
  @+b8: U32 ->
  @+b9: U32 ->
  @+b10: U32 ->
  @+b11: U32 ->
  @+b12: U32 ->
  @+b13: U32 ->
  @+b14: U32 ->
  @+hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool} ->
  @+himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool} ->
  @+hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool} ->
  @+hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool} ->
  @+hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool} ->
  @+hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool} ->
  @+hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool} ->
  @+hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed} ->
  @+hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>} ->
  @+houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32} ->
  @+hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool} ->
  @+htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 19 : U32} ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj.word(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No)

def wp.live_disp(c22: Bool, c21: Bool, c19: Bool, unpack_fn: wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(), fc: wp.FastCon(), fnt: wp.FastNat(), fw: wp.FastWord(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +e22: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 22) == c22 : Bool},
  +e21: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 21) == c21 : Bool},
  +e19: {U32.is_eq(Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 19) == c19 : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wp.prj_if_tags(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
      s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  match c22 c21 c19:
    case True{} _ _:
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +tg = Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))
      +X2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}
      +S2 = Wk.wk.with_regs(M, X2)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +eg15 = Wk.wk.wr_g(True{}, M, X2, 15n)
      +he22 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.con()), S2, tg, 22, eg15, {==})
      +he21 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.nat()), S2, tg, 21, eg15, {==})
      +sNat = Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(), Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word()))
      Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.con())), Mc.Fn.walk.prj.con(), sNat,
        S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 22), he22,
        (%Equal.sym(Bool, U32.is_eq(tg, 22), True{}, e22) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}),
        fc(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, Wk.wk.u32_eq_ok(tg, 22, e22)))
    case False{} True{} _:
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +tg = Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))
      +X2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}
      +S2 = Wk.wk.with_regs(M, X2)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +eg15 = Wk.wk.wr_g(True{}, M, X2, 15n)
      +he22 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.con()), S2, tg, 22, eg15, {==})
      +he21 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.nat()), S2, tg, 21, eg15, {==})
      +sNat = Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(), Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word()))
      +sWord = Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word())
      Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.con())), Mc.Fn.walk.prj.con(), sNat,
        S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 22), he22,
        (%Equal.sym(Bool, U32.is_eq(tg, 22), False{}, e22) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}),
        Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(), sWord,
          S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 21), he21,
          (%Equal.sym(Bool, U32.is_eq(tg, 21), True{}, e21) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}),
          fnt(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, Wk.wk.u32_eq_ok(tg, 21, e21))))
    case False{} False{} True{}:
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +tg = Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))
      +X2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}
      +S2 = Wk.wk.with_regs(M, X2)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +eg15 = Wk.wk.wr_g(True{}, M, X2, 15n)
      +he22 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.con()), S2, tg, 22, eg15, {==})
      +he21 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.nat()), S2, tg, 21, eg15, {==})
      +he19 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.word()), S2, tg, 19, eg15, {==})
      +sNat = Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(), Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word()))
      +sWord = Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word())
      Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.con())), Mc.Fn.walk.prj.con(), sNat,
        S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 22), he22,
        (%Equal.sym(Bool, U32.is_eq(tg, 22), False{}, e22) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}),
        Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(), sWord,
          S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 21), he21,
          (%Equal.sym(Bool, U32.is_eq(tg, 21), False{}, e21) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}),
          Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word(), Cr.Cir.Stmt.nop{},
            S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 19), he19,
            (%Equal.sym(Bool, U32.is_eq(tg, 19), True{}, e19) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}),
            fw(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, Wk.wk.u32_eq_ok(tg, 19, e19)))))
    case False{} False{} False{}:
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +tg = Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca))
      +X2 = {[tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0] : List<&2, U32>}
      +S2 = Wk.wk.with_regs(M, X2)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +eg15 = Wk.wk.wr_g(True{}, M, X2, 15n)
      +he22 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.con()), S2, tg, 22, eg15, {==})
      +he21 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.nat()), S2, tg, 21, eg15, {==})
      +he19 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.word()), S2, tg, 19, eg15, {==})
      +sNat = Mc.M.if(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(), Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word()))
      +sWord = Mc.M.when(Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word())
      Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.con())), Mc.Fn.walk.prj.con(), sNat,
        S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 22), he22,
        (%Equal.sym(Bool, U32.is_eq(tg, 22), False{}, e22) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}),
        Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.nat())), Mc.Fn.walk.prj.nat(), sWord,
          S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 21), he21,
          (%Equal.sym(Bool, U32.is_eq(tg, 21), False{}, e21) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}),
          Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(15n), Mc.M.c(Mc.T.word())), Mc.Fn.walk.prj.word(), Cr.Cir.Stmt.nop{},
            S2, b, K4, Lg.No, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg, 19), he19,
            (%Equal.sym(Bool, U32.is_eq(tg, 19), False{}, e19) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}),
            Wk.wk.tot_nop(funcs, True{}, S2, b, K4, Lg.No,
              wp.prj_general(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, tg, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))))

def wp.prj_live(unpack_fn: wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(), fc: wp.FastCon(), fnt: wp.FastNat(), fw: wp.FastWord(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wp.prj_if_w(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, b15, b16]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No),
    Lg.No):
  match M:
    case Cr.Cir.State{+regsM, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regsM, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +nn = U32.from_nat(List.length(&2, A.Ag, e))
      +wq0 = Hp.Qn(cells, ca)
      +wx = Hp.Fd(2n, cells, ca)
      +tg = Hp.Tg(cells, wx)
      +X0 = {[tc, ca, ce, nn, 0, ca, wx, wq0, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +X1 = {[tc, ca, ce, nn, 0, ca, wx, wq0, b8, b9, b10, b11, b12, b13, b14, tg, b16] : List<&2, U32>}
      +X2 = {[tc, ca, ce, nn, 0, ca, wx, wq0, b8, b9, b10, b11, b12, b13, b14, tg, 0] : List<&2, U32>}
      +S0 = Wk.wk.with_regs(s, X0)
      +S2 = Wk.wk.with_regs(s, X2)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
      -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
      -K4 = {s4 => Lg.Tot.go(funcs, True{}, Mc.M.do([wp.prj_when_u()]), s4, b, K, Lg.No) : Cr.Cir.State -> Type}
      +st_h = {Wk.wk.with_regs(s, cregs) : Cr.Cir.State}
      info = Wk.wk.chs_con_wx_info(x, st_h, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs)
      +hic_wx = Wk.wk.pair_t_elim({K.Mem(L, ca) == True{} : Bool},
        {Hp.V.held.at(x, st_h, wx, 0n, ax) == True{} : Bool} &
        ({Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, st_h, L) == True{} : Bool} &
         ({Hp.V.in(x, st_h, L, wx) == True{} : Bool} & {Lg.St.is_cell(st_h, wx) == True{} : Bool})),
        {Lg.St.is_cell(S0, wx) == True{} : Bool}, info,
        h1 => r1 => Wk.wk.pair_tt_elim({Hp.V.held.at(x, st_h, wx, 0n, ax) == True{} : Bool},
          {Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, st_h, L) == True{} : Bool} &
          ({Hp.V.in(x, st_h, L, wx) == True{} : Bool} & {Lg.St.is_cell(st_h, wx) == True{} : Bool}),
          {Lg.St.is_cell(S0, wx) == True{} : Bool}, r1,
          h2 => r2 => Wk.wk.pair_tt_elim({Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, st_h, L) == True{} : Bool},
            {Hp.V.in(x, st_h, L, wx) == True{} : Bool} & {Lg.St.is_cell(st_h, wx) == True{} : Bool},
            {Lg.St.is_cell(S0, wx) == True{} : Bool}, r2,
            h3 => r3 => Wk.wk.pair_tt_elim({Hp.V.in(x, st_h, L, wx) == True{} : Bool}, {Lg.St.is_cell(st_h, wx) == True{} : Bool},
              {Lg.St.is_cell(S0, wx) == True{} : Bool}, r3, h4 => h5 => h5))))
      +eg7 = Wk.wk.wr_g(True{}, s, X0, 7n)
      +hene0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(7n), Mc.M.c(0), S0, wq0, 0, eg7, {==})
      +hnz = {(%Equal.sym(Bool, U32.is_zero(wq0), False{}, hzF) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == False{} : Bool}; {==}) :
        {U32.is_zero(Cr.Cir.op.eval(Cr.Cir.Op.ne{}, wq0, 0)) == False{} : Bool}}
      +eg6 = Wk.wk.wr_g(True{}, s, X0, 6n)
      +he15 = Wk.wk.eval_tag(True{}, Mc.M.g(6n), S0, wx, eg6, hic_wx)
      +eg15 = Wk.wk.wr_g(True{}, s, X2, 15n)
      +he22 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.con()), S2, tg, 22, eg15, {==})
      +he21 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.nat()), S2, tg, 21, eg15, {==})
      +he19 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(15n), Mc.M.c(Mc.T.word()), S2, tg, 19, eg15, {==})
      -G4 = {Lg.Tot.go(funcs, True{}, wp.prj_if_tags(), S2, b, K4, Lg.No) : Type}
      t4 = wp.live_disp(U32.is_eq(tg, 22), U32.is_eq(tg, 21), U32.is_eq(tg, 19),
        unpack_fn, dec_fn, rel_fn, fc, fnt, fw, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, s, L, tc, ce, e,
        b8, b9, b10, b11, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF, {==}, {==}, {==})
      t3 = Lg.tot.seq.go(funcs, True{}, wp.prj_if_tags(), Mc.M.do([wp.prj_when_u()]), S2, b, K, Lg.No, t4)
      t2 = wp.set_seq_wr(funcs, True{}, 16n, Mc.M.c(0), Mc.M.do([wp.prj_if_tags(), wp.prj_when_u()]),
        s, X1, b, K, 0, {==}, {==}, t3)
      t1 = wp.set_seq_wr(funcs, True{}, 15n, Mc.M.tag(Mc.M.g(6n)), Mc.M.do([wp.prj_set16(), wp.prj_if_tags(), wp.prj_when_u()]),
        s, X0, b, K, tg, he15, {==}, t2)
      Wk.wk.tot_if_t(funcs, True{}, Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), wp.prj_inner(), wp.prj_set43(), S0, b, K, Lg.No,
        Cr.Cir.op.eval(Cr.Cir.Op.ne{}, wq0, 0), hene0, hnz, t1)

def wp.prj_if_w_proof(unpack_fn: wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(), fc: wp.FastCon(), fnt: wp.FastNat(), fw: wp.FastWord(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +sc: List<&2, U32>,
  +RS3: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +h0: {List.get(&2, U32, RS3, 0n) == Some{tc} : Maybe<&2, U32>},
  +h1: {List.get(&2, U32, RS3, 1n) == Some{ca} : Maybe<&2, U32>},
  +h2: {List.get(&2, U32, RS3, 2n) == Some{ce} : Maybe<&2, U32>},
  +h3: {List.get(&2, U32, RS3, 3n) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +h4: {List.get(&2, U32, RS3, 4n) == Some{0} : Maybe<&2, U32>},
  +h5: {List.get(&2, U32, RS3, 5n) == Some{ca} : Maybe<&2, U32>},
  +h6: {List.get(&2, U32, RS3, 6n) == Some{Hp.Fd(2n, Lg.St.cells(M), ca)} : Maybe<&2, U32>},
  +h7: {List.get(&2, U32, RS3, 7n) == Some{Hp.Qn(Lg.St.cells(M), ca)} : Maybe<&2, U32>},
  +hlen3: {List.length(&2, U32, RS3) == 17n : Nat},
  +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hR: {RS3 == [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, wp.prj_if_w(), Wk.wk.with_regs(M, RS3),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No),
    Lg.No):
  +funcs = R.Funcs(extra)
  +b = I.Cells.bytes(Hp.Cx.fi(x), N)
  +S3 = Wk.wk.with_regs(M, RS3)
  +wq0 = Hp.Qn(Lg.St.cells(M), ca)
  +wx = Hp.Fd(2n, Lg.St.cells(M), ca)
  -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
      A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
  -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
  +eg7 = wp.ev_reg(M, RS3, 7n, wq0, h7)
  +hene0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.g(7n), Mc.M.c(0), S3, wq0, 0, eg7, {==})
  K.bool.case(U32.is_zero(wq0), Lg.Tot.go(funcs, True{}, wp.prj_if_w(), S3, b, K, Lg.No),
    hzT => (
      +isne0 = Equal.trans(Bool, U32.is_ne(wq0, 0), Bool.not(U32.is_zero(wq0)), False{},
        {==}, Equal.trans(Bool, Bool.not(U32.is_zero(wq0)), Bool.not(True{}), False{},
          Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(wq0), True{}, hzT), {==}))
      +eopT = Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.ne{}, wq0, 0), Bool.to_u32(U32.is_ne(wq0, 0)), Bool.to_u32(False{}), {==},
        Equal.cong(Bool, U32, z => Bool.to_u32(z), U32.is_ne(wq0, 0), False{}, isne0))
      +eopT0 = Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.ne{}, wq0, 0), Bool.to_u32(False{}), 0, eopT, {==})
      +heT = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), S3),
        Some{Cr.Cir.op.eval(Cr.Cir.Op.ne{}, wq0, 0)}, Some{0}, hene0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(Cr.Cir.Op.ne{}, wq0, 0), 0, eopT0))
      +st_h = {Wk.wk.with_regs(M, cregs) : Cr.Cir.State}
      +hgo = wp.hgo_ca(x, st_h, L, rs, fs, chs, ce, e, ca, A.Ag{q, k, ax}, rest, hs)
      +hquan0 = Wk.wk.chs_con_qn(x, st_h, A.Ag{q, k, ax}, rest, ca, hgo)
      +hquan = Equal.trans(U32, Hp.Qn(Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(st_h), ca), Mc.Img.quan(q),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Qn(z, ca), Lg.St.cells(M), Lg.St.cells(st_h),
          Equal.sym(Cr.Cir.Cells, Lg.St.cells(st_h), Lg.St.cells(M), Wk.wk.with_regs_cells(M, cregs))),
        hquan0)
      +hqz = Equal.trans(Bool, U32.is_zero(Mc.Img.quan(q)), U32.is_zero(wq0), True{},
        Equal.sym(Bool, U32.is_zero(wq0), U32.is_zero(Mc.Img.quan(q)),
          Equal.cong(U32, Bool, z => U32.is_zero(z), wq0, Mc.Img.quan(q), hquan)), hzT)
      +hq0 = wp.q_zero(q, hqz)
      +ewNone = wp.walk_prj_zero(Hp.Cx.ds(x), h, e, q, k, ax, rest, hq0)
      +hl4_3 = wp.lt_len17(4n, RS3, hlen3, {==})
      +RS4 = List.set(&2, U32, RS3, 4n, 3)
      +S4 = Wk.wk.with_regs(M, RS4)
      +h4s = Wk.wk.list_get_set_same(U32, RS3, 4n, 3, hl4_3)
      +hlen4 = Equal.trans(Nat, List.length(&2, U32, RS4), List.length(&2, U32, RS3), 17n,
        Wk.wk.list_len_set(U32, RS3, 4n, 3), hlen3)
      +hreg2a = Wk.wk.list_get_set_other(U32, RS3, 4n, 2n, 3, {==})
      +eg2 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS4, 2n), List.get(&2, U32, RS3, 2n), Some{ce}, hreg2a, h2)
      +hreg2 = Equal.trans(U32, Lg.St.reg(Wk.wk.with_regs(M, RS4), 2n), Maybe.default(&2, U32, List.get(&2, U32, RS4, 2n), 0), ce,
        Wk.wk.wr_sreg(M, RS4, 2n),
        Equal.trans(U32, Maybe.default(&2, U32, List.get(&2, U32, RS4, 2n), 0), Maybe.default(&2, U32, Some{ce}, 0), ce,
          Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, RS4, 2n), Some{ce}, eg2), {==}))
      +hreg1a = Wk.wk.list_get_set_other(U32, RS3, 4n, 1n, 3, {==})
      +eg1 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS4, 1n), List.get(&2, U32, RS3, 1n), Some{ca}, hreg1a, h1)
      +hreg1 = Equal.trans(U32, Lg.St.reg(Wk.wk.with_regs(M, RS4), 1n), Maybe.default(&2, U32, List.get(&2, U32, RS4, 1n), 0), ca,
        Wk.wk.wr_sreg(M, RS4, 1n),
        Equal.trans(U32, Maybe.default(&2, U32, List.get(&2, U32, RS4, 1n), 0), Maybe.default(&2, U32, Some{ca}, 0), ca,
          Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, RS4, 1n), Some{ca}, eg1), {==}))
      +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}), N, hn,
        Wk.wk.size_pos(Bk.Term.Prj{h}))
      +h17 = wp.is_eq17_of_eq(RS4, M, hlen4)
      +h3a = Wk.wk.list_get_set_other(U32, RS3, 4n, 3n, 3, {==})
      +hreg3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(Wk.wk.with_regs(M, RS4), 3n), List.get(&2, U32, RS4, 3n), Some{U32.from_nat(List.length(&2, A.Ag, e))},
        Wk.wk.wr_reg(M, RS4, 3n),
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS4, 3n), List.get(&2, U32, RS3, 3n), Some{U32.from_nat(List.length(&2, A.Ag, e))},
          h3a, h3))
      +hwn = Equal.trans(Bool, I.Mb.is(Lg.Reg(Wk.wk.with_regs(M, RS4), 3n), U32.from_nat(List.length(&2, A.Ag, e))),
        U32.is_eq(U32.from_nat(List.length(&2, A.Ag, e)), U32.from_nat(List.length(&2, A.Ag, e))), True{},
        Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, U32.from_nat(List.length(&2, A.Ag, e))),
          Lg.Reg(Wk.wk.with_regs(M, RS4), 3n), Some{U32.from_nat(List.length(&2, A.Ag, e))}, hreg3),
        Wk.wk.u32_eq_refl(U32.from_nat(List.length(&2, A.Ag, e))))
      +hreg4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(Wk.wk.with_regs(M, RS4), 4n), List.get(&2, U32, RS4, 4n), Some{3},
        Wk.wk.wr_reg(M, RS4, 4n), h4s)
      +hres = Equal.trans(Bool, I.Mb.is(Lg.Reg(Wk.wk.with_regs(M, RS4), 4n), 3), U32.is_eq(3, 3), True{},
        Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 3), Lg.Reg(Wk.wk.with_regs(M, RS4), 4n), Some{3}, hreg4),
        Wk.wk.u32_eq_refl(3))
      +hsf = Wk.wk.with_regs_self(S4)
      +hfix4 = wp.fixed_wr(M, RS4, st0, hfx)
      Wk.wk.tot_if_f(funcs, True{}, Mc.M.ne(Mc.M.g(7n), Mc.M.c(0)), wp.prj_inner(), wp.prj_set43(), S3, b, K, Lg.No, 0, heT, {==},
        Wk.wk.set_wr1(funcs, True{}, 4n, Mc.M.c(3), M, RS3, b, K, 3, {==}, hl4_3,
          Wk.wk.loop_done(funcs, M, RS4, b, Q, 3, h4s, {==},
            (%Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), A.AW.none{}, ewNone) :
              Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, _, Wk.wk.with_regs(M, RS4));
              wp.fin_gen(x, cregs, rs, fs, chs, st0, N, A.AW.none{}, Wk.wk.with_regs(M, RS4), L, e, Con{A.Ag{q, k, ax}, rest},
                wp.h_chain_at(x, M, RS4, cregs, L, rs, fs, chs, ce, e, ca, Con{A.Ag{q, k, ax}, rest},
                  hs, hreg2, hreg1),
                h17, hL, wp.hw_wr(M, RS4, st0, Hp.Cx.fi(x), N, hhw), wp.stat_wr(M, RS4, st0, hst),
                hfix4, wp.out_wr(M, RS4, st0, hout), wp.outn_wr(M, RS4, st0, houtn), hwn, hres)))))),
    hzF => (%Equal.sym(List<&2, U32>, RS3, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, b15, b16], hR) :
        Lg.Tot.go(funcs, True{}, wp.prj_if_w(), Wk.wk.with_regs(M, _), b, K, Lg.No);
      wp.prj_live(unpack_fn, dec_fn, rel_fn, fc, fnt, fw, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca,
        M, L, tc, ce, e, b8, b9, b10, b11, b12, b13, b14, b15, b16, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)))

def wp.len12(+b5: U32, +b6: U32, +b7: U32, +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32) -> {List.length(&2, U32, [b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16]) == 12n : Nat}:
  {==}

# the Prj step on an argument: the registers 5 to 16 are b5 to b16
def wp.prj_step_con(unpack_fn: wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(), fc: wp.FastCon(), fnt: wp.FastNat(), fw: wp.FastWord(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +b5: U32, +b6: U32, +b7: U32, +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj(),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, [b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16])),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No),
    Lg.No):
  +sc = {[b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
  +hsc = wp.len12(b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16)
  +funcs = R.Funcs(extra)
  +b = I.Cells.bytes(Hp.Cx.fi(x), N)
  +n = List.length(&2, A.Ag, e)
  +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, sc)
  +S0 = Wk.wk.with_regs(M, RS0)
  -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
      A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3) : Cr.Cir.State -> Type}
  -K = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No) : Cr.Cir.State -> Type}
  +st_h = {Wk.wk.with_regs(M, cregs) : Cr.Cir.State}
  +hca_nz = Wk.wk.chs_con_nz(x, st_h, L, rs, fs, chs, ce, e, ca, A.Ag{q, k, ax}, rest, hs)
  +hg1 = Wk.wk.wr_g(True{}, M, RS0, 1n)
  +hg1b = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(1n), S0),
    List.get(&2, U32, RS0, 1n), Some{ca}, hg1, wp.pget1(M, tc, ca, ce, n, sc))
  +he0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(1n), Mc.M.c(0), S0, ca, 0, hg1b, {==})
  +eop = Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, ca, 0), Bool.to_u32(False{}), 0,
    Equal.cong(Bool, U32, z => Bool.to_u32(z), U32.is_zero(ca), False{}, hca_nz), {==})
  +he = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), S0),
    Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, ca, 0)}, Some{0}, he0,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, ca, 0), 0, eop))
  +hgo = wp.hgo_ca(x, st_h, L, rs, fs, chs, ce, e, ca, A.Ag{q, k, ax}, rest, hs)
  +hcell_st = Wk.wk.chs_con_cell(x, st_h, A.Ag{q, k, ax}, rest, ca, hgo)
  +hcell_M = Equal.trans(Bool, Lg.St.is_cell(M, ca), Lg.St.is_cell(st_h, ca), True{},
    Equal.sym(Bool, Lg.St.is_cell(st_h, ca), Lg.St.is_cell(M, ca), Wk.wk.with_regs_is_cell(M, ca, cregs)), hcell_st)
  +hr5 = wp.lt_lenRS(5n, tc, ca, ce, n, sc, hsc, {==})
  +RS1 = List.set(&2, U32, RS0, 5n, ca)
  +S1 = Wk.wk.with_regs(M, RS1)
  +hget5_1 = Wk.wk.list_get_set_same(U32, RS0, 5n, ca, hr5)
  +eg5_1 = wp.ev_reg(M, RS1, 5n, ca, hget5_1)
  +hcell_S1 = Equal.trans(Bool, Lg.St.is_cell(S1, ca), Lg.St.is_cell(M, ca), True{},
    Wk.wk.with_regs_is_cell(M, ca, RS1), hcell_M)
  +he7raw = Wk.wk.eval_q(True{}, Mc.M.g(5n), S1, ca, eg5_1, hcell_S1)
  +ecells1 = Wk.wk.with_regs_cells(M, RS1)
  +eqn1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Qn(z, ca), Lg.St.cells(S1), Lg.St.cells(M), ecells1)
  +wq0 = {Hp.Qn(Lg.St.cells(M), ca) : U32}
  +he7 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.q(Mc.M.g(5n)), S1),
    Some{Hp.Qn(Lg.St.cells(S1), ca)}, Some{wq0}, he7raw,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(S1), ca), wq0, eqn1))
  +hr7 = wp.lt_len_set(7n, RS0, 5n, ca, wp.lt_lenRS(7n, tc, ca, ce, n, sc, hsc, {==}))
  +RS2 = List.set(&2, U32, RS1, 7n, wq0)
  +hget5_2a = Wk.wk.list_get_set_other(U32, RS1, 7n, 5n, wq0, {==})
  +hget5_2 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS2, 5n), List.get(&2, U32, RS1, 5n), Some{ca},
    hget5_2a, hget5_1)
  +S2 = Wk.wk.with_regs(M, RS2)
  +eg5_2 = wp.ev_reg(M, RS2, 5n, ca, hget5_2)
  +hcell_S2 = Equal.trans(Bool, Lg.St.is_cell(S2, ca), Lg.St.is_cell(M, ca), True{},
    Wk.wk.with_regs_is_cell(M, ca, RS2), hcell_M)
  +he6raw = Wk.wk.eval_field(True{}, 2n, Mc.M.g(5n), S2, ca, eg5_2, hcell_S2)
  +ecells2 = Wk.wk.with_regs_cells(M, RS2)
  +efd2 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, ca), Lg.St.cells(S2), Lg.St.cells(M), ecells2)
  +wx = {Hp.Fd(2n, Lg.St.cells(M), ca) : U32}
  +he6 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(5n)), S2),
    Some{Hp.Fd(2n, Lg.St.cells(S2), ca)}, Some{wx}, he6raw,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, Lg.St.cells(S2), ca), wx, efd2))
  +hr6 = wp.lt_len_set(6n, RS1, 7n, wq0, wp.lt_len_set(6n, RS0, 5n, ca, wp.lt_lenRS(6n, tc, ca, ce, n, sc, hsc, {==})))
  +RS3 = List.set(&2, U32, RS2, 6n, wx)
  +hget6_3 = Wk.wk.list_get_set_same(U32, RS2, 6n, wx, hr6)
  +hget5_3a = Wk.wk.list_get_set_other(U32, RS2, 6n, 5n, wx, {==})
  +hget5_3 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS3, 5n), List.get(&2, U32, RS2, 5n), Some{ca}, hget5_3a, hget5_2)
  +hget7_3a = Wk.wk.list_get_set_other(U32, RS2, 6n, 7n, wx, {==})
  +hget7_2 = Wk.wk.list_get_set_same(U32, RS1, 7n, wq0, hr7)
  +hget7_3 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS3, 7n), List.get(&2, U32, RS2, 7n), Some{wq0}, hget7_3a, hget7_2)
  +hget0_1 = Wk.wk.list_get_set_other(U32, RS0, 5n, 0n, ca, {==})
  +hget0_2 = Wk.wk.list_get_set_other(U32, RS1, 7n, 0n, wq0, {==})
  +hget0_3 = Wk.wk.list_get_set_other(U32, RS2, 6n, 0n, wx, {==})
  +h0b = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS3, 0n), List.get(&2, U32, RS2, 0n), Some{tc}, hget0_3,
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS2, 0n), List.get(&2, U32, RS1, 0n), Some{tc}, hget0_2,
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS1, 0n), List.get(&2, U32, RS0, 0n), Some{tc}, hget0_1, {==})))
  +hget1_1 = Wk.wk.list_get_set_other(U32, RS0, 5n, 1n, ca, {==})
  +hget1_2 = Wk.wk.list_get_set_other(U32, RS1, 7n, 1n, wq0, {==})
  +hget1_3 = Wk.wk.list_get_set_other(U32, RS2, 6n, 1n, wx, {==})
  +h1b = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS3, 1n), List.get(&2, U32, RS2, 1n), Some{ca}, hget1_3,
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS2, 1n), List.get(&2, U32, RS1, 1n), Some{ca}, hget1_2,
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS1, 1n), List.get(&2, U32, RS0, 1n), Some{ca}, hget1_1,
        wp.pget1(M, tc, ca, ce, n, sc))))
  +hget2_1 = Wk.wk.list_get_set_other(U32, RS0, 5n, 2n, ca, {==})
  +hget2_2 = Wk.wk.list_get_set_other(U32, RS1, 7n, 2n, wq0, {==})
  +hget2_3 = Wk.wk.list_get_set_other(U32, RS2, 6n, 2n, wx, {==})
  +h2b = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS3, 2n), List.get(&2, U32, RS2, 2n), Some{ce}, hget2_3,
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS2, 2n), List.get(&2, U32, RS1, 2n), Some{ce}, hget2_2,
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS1, 2n), List.get(&2, U32, RS0, 2n), Some{ce}, hget2_1, {==})))
  +hget3_1 = Wk.wk.list_get_set_other(U32, RS0, 5n, 3n, ca, {==})
  +hget3_2 = Wk.wk.list_get_set_other(U32, RS1, 7n, 3n, wq0, {==})
  +hget3_3 = Wk.wk.list_get_set_other(U32, RS2, 6n, 3n, wx, {==})
  +h3b = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS3, 3n), List.get(&2, U32, RS2, 3n), Some{U32.from_nat(n)}, hget3_3,
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS2, 3n), List.get(&2, U32, RS1, 3n), Some{U32.from_nat(n)}, hget3_2,
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS1, 3n), List.get(&2, U32, RS0, 3n), Some{U32.from_nat(n)}, hget3_1, {==})))
  +hget4_1 = Wk.wk.list_get_set_other(U32, RS0, 5n, 4n, ca, {==})
  +hget4_2 = Wk.wk.list_get_set_other(U32, RS1, 7n, 4n, wq0, {==})
  +hget4_3 = Wk.wk.list_get_set_other(U32, RS2, 6n, 4n, wx, {==})
  +h4b = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS3, 4n), List.get(&2, U32, RS2, 4n), Some{0}, hget4_3,
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS2, 4n), List.get(&2, U32, RS1, 4n), Some{0}, hget4_2,
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS1, 4n), List.get(&2, U32, RS0, 4n), Some{0}, hget4_1, {==})))
  +hl0_17 = wp.lenRS_17(tc, ca, ce, n, sc, hsc)
  +hl1_17 = Equal.trans(Nat, List.length(&2, U32, RS1), List.length(&2, U32, RS0), 17n, Wk.wk.list_len_set(U32, RS0, 5n, ca), hl0_17)
  +hl2_17 = Equal.trans(Nat, List.length(&2, U32, RS2), List.length(&2, U32, RS1), 17n, Wk.wk.list_len_set(U32, RS1, 7n, wq0), hl1_17)
  +hlen3 = Equal.trans(Nat, List.length(&2, U32, RS3), List.length(&2, U32, RS2), 17n, Wk.wk.list_len_set(U32, RS2, 6n, wx), hl2_17)
  Wk.wk.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(2)), wp.prj_else(), S0, b, K, Lg.No, 0, he, {==},
    wp.set_seq_wr(funcs, True{}, 5n, Mc.M.g(1n), Mc.M.do([wp.prj_set7(), wp.prj_set6(), wp.prj_if_w()]),
      M, RS0, b, K, ca, hg1b, hr5,
      wp.set_seq_wr(funcs, True{}, 7n, Mc.M.q(Mc.M.g(5n)), Mc.M.do([wp.prj_set6(), wp.prj_if_w()]),
        M, RS1, b, K, wq0, he7, hr7,
        wp.set_seq_wr(funcs, True{}, 6n, Mc.M.f(2n, Mc.M.g(5n)), Mc.M.do([wp.prj_if_w()]),
          M, RS2, b, K, wx, he6, hr6,
          wp.tot_then_nop(funcs, True{}, wp.prj_if_w(), Wk.wk.with_regs(M, RS3), b, K,
            wp.prj_if_w_proof(unpack_fn, dec_fn, rel_fn, fc, fnt, fw, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb,
              q, k, ax, rest, ca, M, L, tc, ce, e, sc, RS3, hs, hsc, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn,
              h0b, h1b, h2b, h3b, h4b, hget5_3, hget6_3, hget7_3, hlen3,
                  b8, b9, b10, b11, b12, b13, b14, b15, b16, {==}))))))

def wp.prj_step(unpack_fn: wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(), fc: wp.FastCon(), fnt: wp.FastNat(), fw: wp.FastWord(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ys: List<&2, A.Ag>, +sc: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj(),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, sc)),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, ys), s3), Lg.No),
    Lg.No):
  match ys:
    case Nil{}:
      +funcs = R.Funcs(extra)
      +b = I.Cells.bytes(Hp.Cx.fi(x), N)
      +n = List.length(&2, A.Ag, e)
      +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, sc)
      +S0 = Wk.wk.with_regs(M, RS0)
      -Q = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, []), s3) : Cr.Cir.State -> Type}
      +hca0 = Wk.wk.chs_nil_zero(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs, ce, e, ca, hs)
      +eca0 = K.u32.is_zero_t(ca, hca0)
      +hg1 = Wk.wk.wr_g(True{}, M, RS0, 1n)
      +hg1b = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(1n), S0),
        List.get(&2, U32, RS0, 1n), Some{ca}, hg1, wp.pget1(M, tc, ca, ce, n, sc))
      +he0 = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(1n), Mc.M.c(0), S0, ca, 0, hg1b, {==})
      +eop = Equal.trans(U32, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, ca, 0), Cr.Cir.op.eval(Cr.Cir.Op.eq{}, 0, 0), 1,
        Equal.cong(U32, U32, z => Cr.Cir.op.eval(Cr.Cir.Op.eq{}, z, 0), ca, 0, eca0), wp.peq0())
      +he = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), S0),
        Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, ca, 0)}, Some{1}, he0,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Cir.op.eval(Cr.Cir.Op.eq{}, ca, 0), 1, eop))
      +hl4 = { (%Equal.sym(Nat, List.length(&2, U32, RS0), 5n+List.length(&2, U32, sc), wp.plenRS(tc, ca, ce, n, sc)) :
          {Nat.is_lt(4n, _) == True{} : Bool}; wp.plr4(sc, hsc)) :
        {Nat.is_lt(4n, List.length(&2, U32, RS0)) == True{} : Bool}}
      +hr4 = { (%Equal.sym(Nat, Lg.St.nregs(S0), 5n+List.length(&2, U32, sc), wp.pnregs2(M, tc, ca, ce, n, sc)) :
          {Nat.is_lt(4n, _) == True{} : Bool}; wp.plr4(sc, hsc)) :
        {Nat.is_lt(4n, Lg.St.nregs(S0)) == True{} : Bool}}
      +RS1 = List.set(&2, U32, RS0, 4n, 2)
      +h4s = Wk.wk.list_get_set_same(U32, RS0, 4n, 2, hl4)
      +hz = wp.pz20()
      +e4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(Wk.wk.with_regs(M, RS1), 4n), List.get(&2, U32, RS1, 4n), Some{2},
        Wk.wk.wr_reg(M, RS1, 4n), h4s)
      +b1 = Equal.trans(Bool, I.Mb.is(Lg.Reg(Wk.wk.with_regs(M, RS1), 4n), 2), I.Mb.is(Some{2}, 2), True{},
        Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 2), Lg.Reg(Wk.wk.with_regs(M, RS1), 4n), Some{2}, e4), {==})
      +eg1b = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS1, 1n), List.get(&2, U32, RS0, 1n), Some{ca},
        Wk.wk.list_get_set_other(U32, RS0, 4n, 1n, 2, {==}), wp.pget1(M, tc, ca, ce, n, sc))
      +edef = Equal.trans(U32, Maybe.default(&2, U32, List.get(&2, U32, RS1, 1n), 0), Maybe.default(&2, U32, Some{ca}, 0), ca,
        Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, RS1, 1n), Some{ca}, eg1b), {==})
      +ereg = Equal.trans(U32, Lg.St.reg(Wk.wk.with_regs(M, RS1), 1n), Maybe.default(&2, U32, List.get(&2, U32, RS1, 1n), 0), ca,
        Wk.wk.wr_sreg(M, RS1, 1n), edef)
      +b2 = Equal.trans(Bool, U32.is_zero(Lg.St.reg(Wk.wk.with_regs(M, RS1), 1n)), U32.is_zero(ca), True{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.reg(Wk.wk.with_regs(M, RS1), 1n), ca, ereg), hca0)
      +hres = K.bool.and_i(I.Mb.is(Lg.Reg(Wk.wk.with_regs(M, RS1), 4n), 2), U32.is_zero(Lg.St.reg(Wk.wk.with_regs(M, RS1), 1n)), b1, b2)
      +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(Bk.Term.Prj{h}), Wk.wk.pot(ys), N, hn,
        Wk.wk.size_pos(Bk.Term.Prj{h}))
      Wk.wk.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(1n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(2)), wp.prj_else(), S0, b,
        s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No), Lg.No, 1, he, {==},
        Wk.wk.set_wr1(funcs, True{}, 4n, Mc.M.c(2), M, RS0, b,
          s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, b, Q, Lg.No), 2, {==}, hl4,
          Wk.wk.loop_done(funcs, M, RS1, b, Q, 2, h4s, hz,
            Wk.wk.fin(x, cregs, rs, fs, chs, st0, N, A.AW.waits{}, M, L, tc, ce, e, ca, [], sc, 2,
              hs, hsc, hL, hhw, hst, hfx, hout, houtn, hres))))
    case Con{A.Ag{+q, +k, +ax}, +rest}:
      Wk.wk.sc12(sc, l => Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj(),
          Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, l)),
          I.Cells.bytes(Hp.Cx.fi(x), N),
          s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
            s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
              A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No),
          Lg.No),
        hsc, b5 => b6 => b7 => b8 => b9 => b10 => b11 => b12 => b13 => b14 => b15 => b16 =>
          wp.prj_step_con(unpack_fn, dec_fn, rel_fn, fc, fnt, fw, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb,
            M, L, tc, ce, e, ca, q, k, ax, rest, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
            hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn))

def wp.walk_prj(unpack_fn: wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(), fc: wp.FastCon(), fnt: wp.FastNat(), fw: wp.FastWord(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool}) ->
  Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}):
  M => L => tc => ce => e => ca => ys => sc => hs => hsc => himg => hat => hwin => hn => hhw => hst => hfx => hout => houtn => (
    +sub = {Bk.Term.Prj{h} : Bk.Term}
    +n = List.length(&2, A.Ag, e)
    +RS0 = Wk.wk.RS(tc, ca, ce, n, 0, sc)
    +S0 = Wk.wk.with_regs(M, RS0)
    +b = I.Cells.bytes(Hp.Cx.fi(x), N)
    -Q = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), sub, e, ys), s2) : Cr.Cir.State -> Type}
    +etg = Wk.wk.tag_of(x, M, tc, sub, 11, wp.hk11(), hat, wp.hk2(h))
    +hic = Wk.wk.hic(x, M, cregs, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}, tc, hs, himg)
    Wk.wk.loop_step(R.Funcs(extra), M, RS0, b, Q, tc, 11, {==}, {==}, hic, etg,
      wp.prj_step(unpack_fn, dec_fn, rel_fn, fc, fnt, fw, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb,
        M, L, tc, ce, e, ca, ys, sc, hs, hsc, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn)))
