# compiler: layer B4, the slow body of FN.copy_slow
# =================================================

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
import ./nth.bend as RN
import ./prims.bend as PR
import ./copy.bend as P
import ./copy_loop.bend as LP

# =============================================================================
# Section 1: The slow body, its pieces, and the basic state lemmas
# =============================================================================

def s.c1() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.tag(Mc.M.g(0n)), Mc.M.c(Mc.T.var()))

def s.var_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(12n, Mc.M.f(2n, Mc.M.g(0n))),
    Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
      Mc.M.set(13n, Mc.M.g(1n)),
      Mc.M.nth_in(12n, 13n),
      Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(13n))),
      Mc.M.inc(3n)]),
      Mc.M.poison(3n))])

def s.part_body() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.and(Mc.M.lt(Mc.M.fv(Mc.M.g(5n)), Mc.M.c(Mc.F.fv_max())), Mc.M.le(Mc.M.fv(Mc.M.g(5n)), Mc.M.g(9n))),
    Mc.M.inc(5n),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(5n)), Mc.M.c(Mc.T.var())),
      Mc.M.if(Mc.M.lt(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n)),
        Mc.M.inc(5n),
        Mc.M.do([
          Mc.M.set(12n, Mc.M.sub(Mc.M.f(2n, Mc.M.g(5n)), Mc.M.g(9n))),
          Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), Mc.M.do([
            Mc.M.set(13n, Mc.M.g(1n)),
            Mc.M.nth_in(12n, 13n),
            Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(13n))),
            Mc.M.inc(13n)]),
            Mc.M.poison(13n)),
          Mc.M.put(8n, 7n, Mc.M.g(13n))])),
      Mc.M.do([
        Cr.Cir.Stmt.make{13n,
          Mc.M.or(Mc.M.or(Mc.M.and(Mc.M.f(0n, Mc.M.g(5n)), Mc.M.c(255)), Mc.M.c(Mc.F.build())), Mc.M.shl(Mc.M.entry(1n, Mc.M.g(5n)), Mc.M.c(13))),
          Mc.M.g(4n), Mc.M.f(2n, Mc.M.g(5n)), Mc.M.f(3n, Mc.M.g(5n))},
        Mc.M.put(8n, 7n, Mc.M.g(13n)),
        Mc.M.set(4n, Mc.M.g(13n)),
        Mc.M.set(6n, Mc.M.g(9n))])))

def s.build_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Cr.Cir.Stmt.make{10n, Mc.M.c(U32.or(U32.or(Mc.T.prj(), Mc.F.build()), 8192)), Mc.M.c(0), Mc.M.g(0n), Mc.M.c(0)},
    Mc.M.set(4n, Mc.M.g(10n)),
    Mc.M.set(6n, Mc.M.c(0)),
    Mc.M.while(Mc.M.ne(Mc.M.g(4n), Mc.M.c(0)), Mc.M.do([
      Mc.M.set(8n, Mc.M.g(4n)),
      Mc.M.if(Mc.M.eq(Mc.M.todo(Mc.M.g(8n)), Mc.M.c(0)), Mc.M.do([
        Mc.M.set(4n, Mc.M.f(1n, Mc.M.g(8n))),
        Mc.Fn.copy.finish(),
        Mc.M.when(Mc.M.ne(Mc.M.g(4n), Mc.M.c(0)),
          Mc.M.set(6n, Mc.M.sub(Mc.M.g(6n), Mc.M.bump(Mc.M.g(4n), Mc.M.todo.last(Mc.M.g(4n))))))]),
      Mc.M.do([
        Mc.M.set(7n, Mc.M.todo.first(Mc.M.g(8n))),
        Mc.M.st(0n, Mc.M.g(8n), Mc.M.sub(Mc.M.f(0n, Mc.M.g(8n)), Mc.M.todo.bit(Mc.M.g(7n)))),
        Mc.M.set(5n, Mc.M.get(Mc.M.g(8n), Mc.M.g(7n))),
        Mc.M.set(9n, Mc.M.add(Mc.M.g(6n), Mc.M.bump(Mc.M.g(8n), Mc.M.g(7n)))),
        s.part_body()]))])),
    Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(10n))),
    Mc.M.release(10n)])

def s.build_eq() -> {LP.lp.body() == s.build_body() : Cr.Cir.Stmt}:
  {==}

def s.slow_body() -> Cr.Cir.Stmt:
  Mc.M.if(s.c1(), s.var_body(), s.build_body())

def s.body_eq() -> {P.cp.fn_body(Mc.Fn.copy_slow()) == s.slow_body() : Cr.Cir.Stmt}:
  {==}

def s.reg14(+c: U32, +ce: U32, +cl: U32) -> List<&2, U32>:
  [c, ce, cl, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def s.s0(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) -> Cr.Cir.State:
  P.cp.with_regs(st, s.reg14(c, ce, cl))

def s.with_caller(+st: Cr.Cir.State, +R0: List<&2, U32>) -> Cr.Cir.State:
  P.cp.with_regs(st, R0)

def s.eval_tag(+in_func: Bool, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hreg: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.tag(Mc.M.g(r)), st) == Some{Hp.Tg(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  +ef = P.cp.eval_field(in_func, 0n, Mc.M.g(r), st, c, P.cp.eval_reg_eq(in_func, r, st, c, hreg), hic)
  P.cp.eval_op(in_func, Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63), st,
    Hp.Fd(0n, Lg.St.cells(st), c), 63, ef, {==})

def s.eval_fk(+in_func: Bool, +k: Nat, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hreg: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.f(k, Mc.M.g(r)), st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  P.cp.eval_field(in_func, k, Mc.M.g(r), st, c, P.cp.eval_reg_eq(in_func, r, st, c, hreg), hic)

def s.is_cell_w(+st: Cr.Cir.State, +regs: List<&2, U32>, +c: U32,
  +h: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(P.cp.with_regs(st, regs), c) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def s.is_cell_wo(+st: Cr.Cir.State, +regs: List<&2, U32>, +c: U32,
  +h: {Lg.St.is_cell(P.cp.with_regs(st, regs), c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

def s.pick_f(-A: Data, +b: Bool, +x: A, +y: A, +h: {b == False{} : Bool}) -> {Bool.pick(A, b, x, y) == y : A}:
  match b:
    case True{}:
      K.bool.tf({Bool.pick(A, True{}, x, y) == y : A}, h)
    case False{}:
      {==}

def s.pick_t(-A: Data, +b: Bool, +x: A, +y: A, +h: {b == True{} : Bool}) -> {Bool.pick(A, b, x, y) == x : A}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({Bool.pick(A, False{}, x, y) == x : A}, Equal.sym(Bool, False{}, True{}, h))

def s.reg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hl: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Lg.Reg(st, q),
    Lg.reg.set(st, r, v, q, hl), s.pick_f(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q), hne))

def s.reg_set_eq(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hl: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)), Some{v},
    Lg.reg.set(st, r, v, r, hl), s.pick_t(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r), K.nat.is_eq_refl(r)))

def s.reg14_len(+c: U32, +ce: U32, +cl: U32) -> {List.length(&2, U32, s.reg14(c, ce, cl)) == 14n : Nat}:
  {==}

def s.nregs_s0(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) ->
  {Lg.St.nregs(s.s0(st, c, ce, cl)) == 14n : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.regs_s0(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) ->
  {Lg.St.regs(s.s0(st, c, ce, cl)) == s.reg14(c, ce, cl) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.lt_nregs(+st: Cr.Cir.State, +r: Nat, +h: {Nat.is_lt(r, 14n) == True{} : Bool},
  +heq: {Lg.St.nregs(st) == 14n : Nat}) ->
  {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}:
  %Equal.sym(Nat, Lg.St.nregs(st), 14n, heq) : {Nat.is_lt(r, _) == True{} : Bool}
  h

def s.reg_s0(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32, +r: Nat,
  +hl: {Nat.is_lt(r, 14n) == True{} : Bool}) ->
  {Lg.Reg(s.s0(st, c, ce, cl), r) == List.get(&2, U32, s.reg14(c, ce, cl), r) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(s.s0(st, c, ce, cl), r),
    List.get(&2, U32, Lg.St.regs(s.s0(st, c, ce, cl)), r), List.get(&2, U32, s.reg14(c, ce, cl), r),
    P.cp.reg_regs(s.s0(st, c, ce, cl), r),
    Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, r),
      Lg.St.regs(s.s0(st, c, ce, cl)), s.reg14(c, ce, cl), s.regs_s0(st, c, ce, cl)))

def s.with_caller_s0(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32, +R0: List<&2, U32>,
  +hR0: {R0 == Lg.St.regs(st) : List<&2, U32>}) ->
  {s.with_caller(s.s0(st, c, ce, cl), R0) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      Equal.cong(List<&2, U32>, Cr.Cir.State,
        z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn}, R0, regs, hR0)

def s.nregs_lt_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +hr: {Hp.Room(x, st, L) == True{} : Bool},
  +hl: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) ->
  {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)
  +enr = HpC.cnt.fix.nregs(x, st, hfix)
  %Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_lt(r, _) == True{} : Bool}
  hl

def s.fix_of_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)

# =============================================================================
# Section 2: Arithmetic, canonical local terms, and chains
# =============================================================================

def s.hroom_of_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) == True{} : Bool}:
  HpC.cnt.h.room(x, st, L, rs, fs, chs, hs)

def s.len_le_2p28(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +ce: U32, +es: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool}) ->
  N.Le(List.length(&2, A.Ag, es), U32.to_nat(268435456)):
  +hl = P.cp.chs_len_le_next(x, st, L, rs, fs, ce, es, chs, hs)
  +hr = s.hroom_of_h(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)
  +hnx = HpC.cnt.fix.nx_le(x, st, hfix)
  N.le_trans(List.length(&2, A.Ag, es), U32.to_nat(Lg.St.next(st)), U32.to_nat(268435456),
    hl, HpV.view.u32.le_to_nat(Lg.St.next(st), 268435456, hnx))

def s.cl_to_nat(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +ce: U32, +es: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool}) ->
  {U32.to_nat(U32.from_nat(List.length(&2, A.Ag, es))) == List.length(&2, A.Ag, es) : Nat}:
  P.cp.from_nat_to_nat(List.length(&2, A.Ag, es), 268435456, s.len_le_2p28(x, st, L, rs, fs, ce, es, chs, hs))

def s.lt_to_len(+a: U32, +cl: U32, +n: Nat,
  +h: {U32.is_lt(a, cl) == True{} : Bool},
  +ecl: {U32.to_nat(cl) == n : Nat}) ->
  {Nat.is_lt(U32.to_nat(a), n) == True{} : Bool}:
  +hle = Z.lt.of(a, cl, h)
  +hle2 = N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(cl), n, ecl, hle)
  P.cp.nat_lt_of_le_succ(U32.to_nat(a), n, hle2)

def s.not_lt_to_len_le(+a: U32, +cl: U32, +n: Nat,
  +h: {U32.is_lt(a, cl) == False{} : Bool},
  +ecl: {U32.to_nat(cl) == n : Nat}) ->
  N.Le(n, U32.to_nat(a)):
  +hle = P.cp.u32_not_lt_le(a, cl, h)
  N.le_rw_l(U32.to_nat(cl), n, U32.to_nat(a), ecl, hle)

def s.env_sub_get(es: List<&2, A.Ag>, j: Nat, +u: Bk.Term,
  +h: {List.get(&2, Bk.Term, A.Ag.terms(es), j) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {El.Env.sub(A.Ag.terms(es), j) == u : Bk.Term}:
  match es:
    case Nil{}:
      P.cp.none_ne_some(Bk.Term, {El.Env.sub(A.Ag.terms(es), j) == u : Bk.Term}, u, h)
    case Con{A.Ag{+q, +k, +t}, +rest}:
      match j:
        case 0n:
          P.cp.some_eq(Bk.Term, t, u, h)
        case 1n+j1:
          s.env_sub_get(rest, j1, u, h)

def s.canon_of_held_at(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +hh: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  {C.Canon.is_at(t, d) == True{} : Bool}:
  +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), hh)
  +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), hh)
  P.cp.vis_inv(Hp.V.at(x, st, c, d), t, {C.Canon.is_at(t, d) == True{} : Bool}, his,
    u => er => eu => (
      +etm = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d), Some{u}, Some{t},
        er, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, eu))
      Hp.view.canon(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d, t, hrc, etm)))

def s.canon_term_id(+t: Bk.Term, +d: Nat, +h: {C.Canon.is_at(t, d) == True{} : Bool}) ->
  {C.Canon.term(t, d) == t : Bk.Term}:
  C.term.is_eq_ok(C.Canon.term(t, d), t, h)

def s.is_cell_with_regs_conv(+st: Cr.Cir.State, +regs: List<&2, U32>, +c: U32,
  +h: {Lg.St.is_cell(P.cp.with_regs(st, regs), c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      h

# =============================================================================
# Section 3: FPost from inc and state lemmas
# =============================================================================

def s.cells_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.cells(st) == Lg.St.cells(P.cp.with_regs(st, regs)) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.next_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.next(st) == Lg.St.next(P.cp.with_regs(st, regs)) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.fixed_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.fixed(st) == Lg.St.fixed(P.cp.with_regs(st, regs)) : Lg.St.Fixed}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.out_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.out(st) == Lg.St.out(P.cp.with_regs(st, regs)) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.outn_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.outn(st) == Lg.St.outn(P.cp.with_regs(st, regs)) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.stat_wr(st: Cr.Cir.State, +regs: List<&2, U32>) -> {R.Stat(st) == R.Stat(P.cp.with_regs(st, regs)) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.cells_ew(+st: Cr.Cir.State, +sv: Cr.Cir.State, +regs: List<&2, U32>,
  +ew: {P.cp.with_regs(sv, regs) == st : Cr.Cir.State}) ->
  {Lg.St.cells(sv) == Lg.St.cells(st) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(sv), Lg.St.cells(P.cp.with_regs(sv, regs)), Lg.St.cells(st),
    s.cells_wr(sv, regs), Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z), P.cp.with_regs(sv, regs), st, ew))

def s.next_ew(+st: Cr.Cir.State, +sv: Cr.Cir.State, +regs: List<&2, U32>,
  +ew: {P.cp.with_regs(sv, regs) == st : Cr.Cir.State}) ->
  {Lg.St.next(sv) == Lg.St.next(st) : U32}:
  Equal.trans(U32, Lg.St.next(sv), Lg.St.next(P.cp.with_regs(sv, regs)), Lg.St.next(st),
    s.next_wr(sv, regs), Equal.cong(Cr.Cir.State, U32, z => Lg.St.next(z), P.cp.with_regs(sv, regs), st, ew))

def s.stat_ew(+st: Cr.Cir.State, +sv: Cr.Cir.State, +regs: List<&2, U32>,
  +ew: {P.cp.with_regs(sv, regs) == st : Cr.Cir.State}) ->
  {R.Stat(sv) == R.Stat(st) : Nat}:
  Equal.trans(Nat, R.Stat(sv), R.Stat(P.cp.with_regs(sv, regs)), R.Stat(st),
    s.stat_wr(sv, regs), Equal.cong(Cr.Cir.State, Nat, z => R.Stat(z), P.cp.with_regs(sv, regs), st, ew))

def s.fixed_ew(+st: Cr.Cir.State, +sv: Cr.Cir.State, +regs: List<&2, U32>,
  +ew: {P.cp.with_regs(sv, regs) == st : Cr.Cir.State}) ->
  {Lg.St.fixed(sv) == Lg.St.fixed(st) : Lg.St.Fixed}:
  Equal.trans(Lg.St.Fixed, Lg.St.fixed(sv), Lg.St.fixed(P.cp.with_regs(sv, regs)), Lg.St.fixed(st),
    s.fixed_wr(sv, regs), Equal.cong(Cr.Cir.State, Lg.St.Fixed, z => Lg.St.fixed(z), P.cp.with_regs(sv, regs), st, ew))

def s.out_ew(+st: Cr.Cir.State, +sv: Cr.Cir.State, +regs: List<&2, U32>,
  +ew: {P.cp.with_regs(sv, regs) == st : Cr.Cir.State}) ->
  {Lg.St.out(sv) == Lg.St.out(st) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, Lg.St.out(sv), Lg.St.out(P.cp.with_regs(sv, regs)), Lg.St.out(st),
    s.out_wr(sv, regs), Equal.cong(Cr.Cir.State, List<&2, Word(8n)>, z => Lg.St.out(z), P.cp.with_regs(sv, regs), st, ew))

def s.outn_ew(+st: Cr.Cir.State, +sv: Cr.Cir.State, +regs: List<&2, U32>,
  +ew: {P.cp.with_regs(sv, regs) == st : Cr.Cir.State}) ->
  {Lg.St.outn(sv) == Lg.St.outn(st) : U32}:
  Equal.trans(U32, Lg.St.outn(sv), Lg.St.outn(P.cp.with_regs(sv, regs)), Lg.St.outn(st),
    s.outn_wr(sv, regs), Equal.cong(Cr.Cir.State, U32, z => Lg.St.outn(z), P.cp.with_regs(sv, regs), st, ew))

def s.reg_of_regs(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +r: Nat,
  +e: {Lg.St.regs(s1) == Lg.St.regs(s2) : List<&2, U32>}) ->
  {Lg.Reg(s1, r) == Lg.Reg(s2, r) : Maybe<&2, U32>}:
  match s1 s2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      +h1 : {Lg.Reg(s1, r) == List.get(&2, U32, Lg.St.regs(s1), r) : Maybe<&2, U32>} = P.cp.reg_regs(s1, r)
      +h2 : {Lg.Reg(s2, r) == List.get(&2, U32, Lg.St.regs(s2), r) : Maybe<&2, U32>} = P.cp.reg_regs(s2, r)
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r), List.get(&2, U32, Lg.St.regs(s1), r), Lg.Reg(s2, r),
        h1, Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(s1), r), List.get(&2, U32, Lg.St.regs(s2), r), Lg.Reg(s2, r),
          Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, r), Lg.St.regs(s1), Lg.St.regs(s2), e),
          Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, r), List.get(&2, U32, Lg.St.regs(s2), r), h2)))

def s.hw_of_eq_next(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +n: Nat,
  +eq: {Lg.St.next(st2) == Lg.St.next(st) : U32}) ->
  {R.Hw(st, st2, fi, n) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), eq) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), n))) == True{} : Bool}
  P.cp.nat_max_le_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), n))

def s.post_of_inc(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>,
  +sv: Cr.Cir.State, +sv2: Cr.Cir.State, +c0: U32, +u: Bk.Term,
  +ew: {P.cp.with_regs(sv, Lg.St.regs(st)) == st : Cr.Cir.State},
  +hr3: {Lg.Reg(sv, 3n) == Some{c0} : Maybe<&2, U32>},
  +heu: {u == A.AM.copy(t, es) : Bk.Term},
  +hnz: {U32.is_zero(c0) == False{} : Bool},
  p: P.cp.IncPost(x, Lg.St.regs(st), sv, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, c0, 0n, u, sv2)) ->
  P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sv2):
  match p:
    case Tuple{+ereg, Tuple{+efix, Tuple{+eout, Tuple{+eoutn, hok}}}}:
      +ecells = s.cells_ew(st, sv, Lg.St.regs(st), ew)
      +enx1 = s.next_ew(st, sv, Lg.St.regs(st), ew)
      +estat_s = s.stat_ew(st, sv, Lg.St.regs(st), ew)
      +efix_s = s.fixed_ew(st, sv, Lg.St.regs(st), ew)
      +eout_s = s.out_ew(st, sv, Lg.St.regs(st), ew)
      +eoutn_s = s.outn_ew(st, sv, Lg.St.regs(st), ew)
      +hreg3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(sv2, 3n), Lg.Reg(sv, 3n), Some{c0},
        s.reg_of_regs(sv2, sv, 3n, ereg), hr3)
      +efix2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(sv2), Lg.St.fixed(sv), Lg.St.fixed(st), efix, efix_s)
      +eout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(sv2), Lg.St.out(sv), Lg.St.out(st), eout, eout_s)
      +eoutn2 = Equal.trans(U32, Lg.St.outn(sv2), Lg.St.outn(sv), Lg.St.outn(st), eoutn, eoutn_s)
      P.cp.and4_e(Hp.H(x, P.cp.with_regs(sv2, Lg.St.regs(st)), L, Con{Hp.Rt{c0, 0n, u}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        Hp.Agree(L, Lg.St.cells(sv), Lg.St.cells(sv2)),
        U32.is_eq(Lg.St.next(sv2), Lg.St.next(sv)),
        Nat.is_le(R.Stat(sv2), R.Stat(sv)), hok,
        P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sv2),
        hH => hag => enx2 => hstat => (
          +enx_b = HpV.agree.u32.cmp.eq(Lg.St.next(sv2), Lg.St.next(sv), enx2)
          +enx_st = Equal.trans(U32, Lg.St.next(sv2), Lg.St.next(sv), Lg.St.next(st), enx_b, enx1)
          +hhw = s.hw_of_eq_next(st, sv2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t))), enx_st)
          +hH2 = Equal.trans(Bool,
            Hp.H(x, P.cp.with_regs(sv2, Lg.St.regs(st)), L, Con{Hp.Rt{c0, 0n, A.AM.copy(t, es)}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
            Hp.H(x, P.cp.with_regs(sv2, Lg.St.regs(st)), L, Con{Hp.Rt{c0, 0n, u}, rs}, fs, Con{Hp.Ch{ce, es}, chs}), True{},
            Equal.cong(Bk.Term, Bool, z => Hp.H(x, P.cp.with_regs(sv2, Lg.St.regs(st)), L, Con{Hp.Rt{c0, 0n, z}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
              A.AM.copy(t, es), u, Equal.sym(Bk.Term, u, A.AM.copy(t, es), heu)), hH)
          +hag2 = Equal.trans(Bool, Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(sv2)), Hp.Agree(L, Lg.St.cells(sv), Lg.St.cells(sv2)), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, z, Lg.St.cells(sv2)), Lg.St.cells(st), Lg.St.cells(sv), Equal.sym(Cr.Cir.Cells, Lg.St.cells(sv), Lg.St.cells(st), ecells)), hag)
          +hstat2 = Equal.trans(Bool, Nat.is_le(R.Stat(sv2), R.Stat(st)), Nat.is_le(R.Stat(sv2), R.Stat(sv)), True{},
            Equal.sym(Bool, Nat.is_le(R.Stat(sv2), R.Stat(sv)), Nat.is_le(R.Stat(sv2), R.Stat(st)),
              Equal.cong(Nat, Bool, z => Nat.is_le(R.Stat(sv2), z), R.Stat(sv), R.Stat(st), estat_s)), hstat)
          +hle = P.cp.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
            N.le_add_r(List.length(&2, U32, L), R.Copy.cells(t)))
          +hok2 = P.cp.and6_i(Bool.not(U32.is_zero(c0)),
            Hp.H(x, P.cp.with_regs(sv2, Lg.St.regs(st)), L, Con{Hp.Rt{c0, 0n, A.AM.copy(t, es)}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
            Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(sv2)),
            Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
            R.Hw(st, sv2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))),
            Nat.is_le(R.Stat(sv2), R.Stat(st)), K.bool.not_f(U32.is_zero(c0), hnz), hH2, hag2, hle, hhw, hstat2)
          (c0, (L, (hreg3, (efix2, (eout2, (eoutn2, hok2))))))))

def s.subst_var0(es: List<&2, A.Ag>, j: Nat) ->
  {El.Term.subst(Bk.Term.Var{j}, A.Ag.terms(es), 0n) == El.Env.sub(A.Ag.terms(es), j) : Bk.Term}:
  {==}

def s.am_copy_of_term_eq(+t: Bk.Term, +v: Bk.Term, +es: List<&2, A.Ag>,
  +et: {t == v : Bk.Term}) ->
  {A.AM.copy(t, es) == C.Canon.term(El.Term.subst(v, A.Ag.terms(es), 0n), 0n) : Bk.Term}:
  Equal.cong(Bk.Term, Bk.Term, z => C.Canon.term(El.Term.subst(z, A.Ag.terms(es), 0n), 0n), t, v, et)

def s.am_copy_var_eq(es: List<&2, A.Ag>, j: Nat, +u: Bk.Term,
  +hsub: {El.Env.sub(A.Ag.terms(es), j) == u : Bk.Term},
  +hcan: {C.Canon.is_at(u, 0n) == True{} : Bool}) ->
  {A.AM.copy(Bk.Term.Var{j}, es) == u : Bk.Term}:
  Equal.trans(Bk.Term, A.AM.copy(Bk.Term.Var{j}, es),
    C.Canon.term(El.Env.sub(A.Ag.terms(es), j), 0n), u,
    Equal.cong(Bk.Term, Bk.Term, z => C.Canon.term(z, 0n), El.Term.subst(Bk.Term.Var{j}, A.Ag.terms(es), 0n),
      El.Env.sub(A.Ag.terms(es), j), s.subst_var0(es, j)),
    Equal.trans(Bk.Term, C.Canon.term(El.Env.sub(A.Ag.terms(es), j), 0n), C.Canon.term(u, 0n), u,
      Equal.cong(Bk.Term, Bk.Term, z => C.Canon.term(z, 0n), El.Env.sub(A.Ag.terms(es), j), u, hsub),
      s.canon_term_id(u, 0n, hcan)))
def s.nregs_set_eq(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +h: {Lg.St.nregs(st) == 14n : Nat}) ->
  {Lg.St.nregs(Lg.St.set(st, r, v)) == 14n : Nat}:
  Equal.trans(Nat, Lg.St.nregs(Lg.St.set(st, r, v)), Lg.St.nregs(st), 14n, Lg.nregs.set(st, r, v), h)

def s.nregs_store_eq(+st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32,
  +h: {Lg.St.nregs(st) == 14n : Nat}) ->
  {Lg.St.nregs(Lg.St.store(st, k, c, v)) == 14n : Nat}:
  Equal.trans(Nat, Lg.St.nregs(Lg.St.store(st, k, c, v)), Lg.St.nregs(st), 14n, Lg.nregs.store(st, k, c, v), h)

def s.reg_set_state(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hl: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hq: {Nat.is_eq(r, q) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Some{v},
    Lg.reg.set(st, r, v, q, hl), s.pick_t(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q), hq))

def s.reg_store_ne(+st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +q: Nat) ->
  {Lg.Reg(Lg.St.store(st, k, c, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Lg.reg.store(st, k, c, v, q)

def s.eval_set_reg(+in_func: Bool, +st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hq: {Lg.Reg(Lg.St.set(st, r, v), q) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.g(q), Lg.St.set(st, r, v)) == Some{v} : Maybe<&2, U32>}:
  P.cp.eval_reg_eq(in_func, q, Lg.St.set(st, r, v), v, hq)

def s.wr_s0_set(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32, +r: Nat, +v: U32,
  +R0: List<&2, U32>, +hR0: {R0 == Lg.St.regs(st) : List<&2, U32>}) ->
  {P.cp.with_regs(Lg.St.set(s.s0(st, c, ce, cl), r, v), R0) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      Equal.cong(List<&2, U32>, Cr.Cir.State,
        z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn}, R0, regs, hR0)

def s.held_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +u: Bk.Term,
  +h: {Hp.V.Held(x, st, L, c, d, u) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), u), h)

def s.held_is(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +u: Bk.Term,
  +h: {Hp.V.Held(x, st, L, c, d, u) == True{} : Bool}) ->
  {Hp.V.is(Hp.V.at(x, st, c, d), u) == True{} : Bool}:
  K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), u), h)

def s.vin_cells(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +ec: {Lg.St.cells(st1) == Lg.St.cells(st2) : Cr.Cir.Cells}) ->
  {Hp.V.in(x, st1, L, c) == Hp.V.in(x, st2, L, c) : Bool}:
  match st1 st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Cr.Cir.Cells, Bool, m => K.Mem(L, c) || Hp.V.img(x, m, c), Lg.St.cells(st1), Lg.St.cells(st2), ec)

def s.allin_cells(ps: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +ec: {Lg.St.cells(st1) == Lg.St.cells(st2) : Cr.Cir.Cells}) ->
  {Hp.V.all.in(ps, x, st1, L) == Hp.V.all.in(ps, x, st2, L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +e1 = s.vin_cells(x, st1, st2, L, p, ec)
      +e2 = s.allin_cells(rest, x, st1, st2, L, ec)
      Equal.trans(Bool, Hp.V.all.in(Con{p, rest}, x, st1, L), Bool.and(Hp.V.in(x, st2, L, p), Hp.V.all.in(rest, x, st1, L)),
        Bool.and(Hp.V.in(x, st2, L, p), Hp.V.all.in(rest, x, st2, L)),
        Equal.cong(Bool, Bool, z => z && Hp.V.all.in(rest, x, st1, L), Hp.V.in(x, st1, L, p), Hp.V.in(x, st2, L, p), e1),
        Equal.cong(Bool, Bool, z => Hp.V.in(x, st2, L, p) && z, Hp.V.all.in(rest, x, st1, L), Hp.V.all.in(rest, x, st2, L), e2))

def s.allin_ps(ps1: List<&2, U32>, +ps2: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +eps: {ps1 == ps2 : List<&2, U32>}) ->
  {Hp.V.all.in(ps1, x, st, L) == Hp.V.all.in(ps2, x, st, L) : Bool}:
  Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), ps1, ps2, eps)

def s.rc_cong(+g1: Nat, +g2: Nat, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat,
  +eg: {g1 == g2 : Nat}, +em: {m1 == m2 : Cr.Cir.Cells}) ->
  {Hp.V.rc(g1, m1, c, d) == Hp.V.rc(g2, m2, c, d) : Bool}:
  Equal.trans(Bool, Hp.V.rc(g1, m1, c, d), Hp.V.rc(g1, m2, c, d), Hp.V.rc(g2, m2, c, d),
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.rc(g1, z, c, d), m1, m2, em),
    Equal.cong(Nat, Bool, z => Hp.V.rc(z, m2, c, d), g1, g2, eg))

def s.post_inc_nop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>,
  +sv: Cr.Cir.State, +sv2: Cr.Cir.State, +b: Nat, +c0: U32, +u: Bk.Term,
  +ew: {P.cp.with_regs(sv, Lg.St.regs(st)) == st : Cr.Cir.State},
  +hr3: {Lg.Reg(sv, 3n) == Some{c0} : Maybe<&2, U32>},
  +heu: {u == A.AM.copy(t, es) : Bk.Term},
  +hnz: {U32.is_zero(c0) == False{} : Bool},
  p: P.cp.IncPost(x, Lg.St.regs(st), sv, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, c0, 0n, u, sv2)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, sv2, b, sx => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sx), Lg.No):
  P.cp.tot_nop(funcs, True{}, sv2, b, sx => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sx),
    s.post_of_inc(x, st, L, rs, fs, chs, t, ce, es, sv, sv2, c0, u, ew, hr3, heu, hnz, p))

def s.local_tail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>,
  +sn: Cr.Cir.State, +b: Nat, +arg: U32, +loc: U32, +u: Bk.Term,
  +ew_n: {P.cp.with_regs(sn, Lg.St.regs(st)) == st : Cr.Cir.State},
  +hr13: {Lg.Reg(sn, 13n) == Some{arg} : Maybe<&2, U32>},
  +hcell13: {Lg.St.is_cell(sn, arg) == True{} : Bool},
  +hloc: {Hp.Fd(2n, Lg.St.cells(sn), arg) == loc : U32},
  +hn14: {Lg.St.nregs(sn) == 14n : Nat},
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, loc, 0n, u) == True{} : Bool},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc, 0n) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +heu: {u == A.AM.copy(t, es) : Bk.Term},
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(13n))), Mc.M.inc(3n)]),
    sn, b, st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +m = Lg.St.cells(sn)
  +ef = P.cp.eval_field(True{}, 2n, Mc.M.g(13n), sn, arg,
    P.cp.eval_reg_eq(True{}, 13n, sn, arg, hr13), hcell13)
  +evloc = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(13n)), sn),
    Some{Hp.Fd(2n, m, arg)}, Some{loc}, ef, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, m, arg), loc, hloc))
  +hl3 = s.lt_nregs(sn, 3n, {==}, hn14)
  +sv = Lg.St.set(sn, 3n, loc)
  +hr1 = s.reg_set_state(sn, 3n, loc, 3n, hl3, {==})
  +ew_sv = Equal.trans(Cr.Cir.State, P.cp.with_regs(sv, Lg.St.regs(st)), P.cp.with_regs(sn, Lg.St.regs(st)), st,
    P.cp.with_regs_set(sn, 3n, loc, Lg.St.regs(st)), ew_n)
  +hnz = P.cp.room_in_nz(x, st, L, loc, hroom, s.held_in(x, st, L, loc, 0n, u, hheld))
  +stw = P.cp.with_regs(sv, Lg.St.regs(st))
  +hheld_sv = Equal.trans(Bool, Hp.V.Held(x, stw, L, loc, 0n, u), Hp.V.Held(x, st, L, loc, 0n, u), True{},
    Equal.cong(Cr.Cir.State, Bool, z => Hp.V.Held(x, z, L, loc, 0n, u), stw, st, ew_sv), hheld)
  +ec_sv_sn = Lg.cells.set(sn, 3n, loc)
  +ec_sv_st = Equal.trans(Cr.Cir.Cells, Lg.St.cells(sv), Lg.St.cells(sn), Lg.St.cells(st),
    ec_sv_sn, s.cells_ew(st, sn, Lg.St.regs(st), ew_n))
  +en_sv_st = Equal.trans(U32, Lg.St.next(sv), Lg.St.next(sn), Lg.St.next(st),
    Lg.next.set(sn, 3n, loc), s.next_ew(st, sn, Lg.St.regs(st), ew_n))
  +ec_stw_st = Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z), stw, st, ew_sv)
  +hrc_sv = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc, 0n),
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc, 0n), True{},
    s.rc_cong(U32.to_nat(Lg.St.next(sv)), U32.to_nat(Lg.St.next(st)), Lg.St.cells(sv), Lg.St.cells(st), loc, 0n,
      Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(sv), Lg.St.next(st), en_sv_st), ec_sv_st), hrc)
  +eps_ps = Equal.trans(List<&2, U32>,
    Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc),
    Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc),
      Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(sv), loc),
      Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc),
      Equal.cong(Nat, List<&2, U32>, g => Hp.V.cells(g, Lg.St.cells(sv), loc),
        U32.to_nat(Lg.St.next(sv)), U32.to_nat(Lg.St.next(st)),
        Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(sv), Lg.St.next(st), en_sv_st)),
      Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, loc),
        Lg.St.cells(sv), Lg.St.cells(st), ec_sv_st)),
    {==})
  +hall_sv = Equal.trans(Bool,
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc), x, stw, L),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc), x, st, L), True{},
    Equal.trans(Bool,
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc), x, stw, L),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc), x, stw, L),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc), x, st, L),
      s.allin_ps(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc), x, stw, L, eps_ps),
      s.allin_cells(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), loc), x, stw, st, L, ec_stw_st)),
    hall)
  +hn2 = K.bool.and_i(Hp.V.Held(x, stw, L, loc, 0n, u),
    Hp.V.rc(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc, 0n), hheld_sv, hrc_sv)
  +hn = K.bool.and_i(Hp.V.Held(x, stw, L, loc, 0n, u) && Hp.V.rc(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sv)), Lg.St.cells(sv), loc), x, stw, L), hn2, hall_sv)
  +hs_sv = {(%Equal.sym(Cr.Cir.State, P.cp.with_regs(sv, Lg.St.regs(st)), st, ew_sv) : {Hp.H(x, _, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool}; hs) :
    {Hp.H(x, P.cp.with_regs(sv, Lg.St.regs(st)), L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool}}
  -Qf = {sx => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sx) : Cr.Cir.State -> Type}
  -Qn = {sx => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, sx, b, Qf, Lg.No) : Cr.Cir.State -> Type}
  Lg.tot.seq.go(funcs, True{}, Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(13n))), Mc.M.do([Mc.M.inc(3n)]), sn, b,
    Qf, Lg.No,
    Lg.tot.of_wp.go(funcs, True{}, Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(13n))), sn, b,
      h => y => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.inc(3n)]), y, b, Qf, Lg.No), Lg.No,
      P.cp.wp_set(funcs, True{}, 3n, Mc.M.f(2n, Mc.M.g(13n)), sn, b,
        h => y => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.inc(3n)]), y, b, Qf, Lg.No), Lg.No,
        loc, evloc, hl3,
        Lg.tot.seq.go(funcs, True{}, Mc.M.inc(3n), Cr.Cir.Stmt.nop{}, sv, b, Qf, Lg.No,
          P.cp.tot_inc_in(funcs, x, Lg.St.regs(st), sv, b, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, 3n, loc, 0n, u,
            hs_sv, hr1, hn, hb, Qn,
            st3 => p => s.post_inc_nop(funcs, x, st, L, rs, fs, chs, t, ce, es, sv, st3, b, loc, u, ew_sv, hr1, heu, hnz, p))))))
def s.ElemT(+es: List<&2, A.Ag>, +j: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ce: U32) -> Type:
  &u:Bk.Term ->
    {List.get(&2, Bk.Term, A.Ag.terms(es), j) == Some{u} : Maybe<&2, Bk.Term>} &
    ({Hp.V.own(x, st, R.Nth(j, Lg.St.cells(st), ce)) == True{} : Bool} &
     ({Lg.St.is_cell(st, R.Nth(j, Lg.St.cells(st), ce)) == True{} : Bool} &
      ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce)), 0n, u) == True{} : Bool} &
       ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce))) == True{} : Bool} &
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), ce))), x, st, L) == True{} : Bool}))))

def s.chain_elem(+es: List<&2, A.Ag>, +j: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hj: {Nat.is_lt(j, List.length(&2, A.Ag, es)) == True{} : Bool}) ->
  s.ElemT(es, j, x, st, L, ce):
  +m = Lg.St.cells(st)
  +hchs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), HpC.cnt.h.room(x, st, L, rs, fs, hchs2, hs))
  +hchs0 = HpC.cnt.h.chs(x, st, L, rs, fs, hchs2, hs)
  +hall = K.bool.and_l(Hp.Chs.all(hchs2, x, st), Hp.V.nodup(Hp.Chs.nodes(hchs2, m)), hchs0)
  +hgo = K.bool.and_l(Hp.Chs.go(es, x, st, ce), Hp.Chs.all(chs, x, st), hall)
  +hcov0 = HpC.cnt.h.cov(x, st, L, rs, fs, hchs2, hs)
  +hcov_go0 = HpV.view.bool.and3_1(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, hchs2)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, hchs2), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov0)
  +hall_in0 = HpV.view.bool.and3_2(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, hchs2)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, hchs2), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov0)
  +sp0 = Lg.St.reg(st, Mc.R.sp())
  +hfc_in = P.cp.all_in_append_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(hchs2, st)), x, st, L, hall_in0)
  +hchs_in = P.cp.all_in_append_r(Hp.Frs.cells(fs, st, sp0), Hp.Chs.cells(hchs2, st), x, st, L, hfc_in)
  +hin_es = P.cp.all_in_append_l(Hp.Chs.cells.go(es, st, ce), Hp.Chs.cells(chs, st), x, st, L, hchs_in)
  +hsub_L0 = P.cp.outer_nodes_info.p1(x, st, L, rs, fs, hchs2, hs)
  +hnb_ns = P.cp.all_not_build_of_cov(P.cp.outer_nodes(fs, hchs2, st), L, m, Hp.V.held(st, rs, fs, hchs2), hsub_L0, hcov_go0)
  +hnb_c = P.cp.all_not_build_app_r(Hp.Frs.nodes(fs, m, sp0), Hp.Chs.nodes(hchs2, m), m, hnb_ns)
  +hnb = P.cp.all_not_build_app_l(Hp.Chs.nodes.go(es, m, ce), Hp.Chs.nodes(chs, m), m, hnb_c)
  P.cp.nth_chain_elem(es, j, x, st, L, ce, hgo, hnb, hin_es, hj)

def s.S0(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) -> Cr.Cir.State:
  P.cp.with_regs(st, s.reg14(c, ce, cl))

def s.S1(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) -> Cr.Cir.State:
  Lg.St.set(s.S0(st, c, ce, cl), 12n, Hp.Fd(2n, Lg.St.cells(st), c))

def s.S2(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) -> Cr.Cir.State:
  Lg.St.set(s.S1(st, c, ce, cl), 13n, ce)

def s.then_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(13n, Mc.M.g(1n)),
    Mc.M.nth_in(12n, 13n),
    Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(13n))),
    Mc.M.inc(3n)])

def s.var_true_e(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 0 : U32},
  +hlt: {U32.is_lt(Hp.Fd(2n, Lg.St.cells(st), c), U32.from_nat(List.length(&2, A.Ag, es))) == True{} : Bool},
  p: s.ElemT(es, U32.to_nat(Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L, ce)) ->
  Lg.Tot.go(funcs, True{}, s.then_body(), s.S1(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es))), b,
    st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      (+u, ps) = p
      (+eget, ps1) = ps
      (+hown, ps2) = ps1
      (+hcellarg, ps3) = ps2
      (+hheldat, ps4) = ps3
      (+hinl, halll) = ps4
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cl = U32.from_nat(List.length(&2, A.Ag, es))
      +F2 = Hp.Fd(2n, cells, c)
      +j = U32.to_nat(F2)
      +S0 = {Cr.Cir.State{s.reg14(c, ce, cl), cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +S1 = Lg.St.set(S0, 12n, F2)
      +S2 = Lg.St.set(S1, 13n, ce)
      +his = s.held_is(x, s, L, c, d0, t, hheld)
      +et = P.cp.vis_inv(Hp.V.at(x, s, c, d0), t, {t == Bk.Term.Var{j} : Bk.Term}, his,
        u => er => eu => (
          +ut = P.cp.vtm_var(U32.to_nat(next), x, cells, c, d0, u, er, htg, hfv)
          Equal.trans(Bk.Term, t, u, Bk.Term.Var{j}, Equal.sym(Bk.Term, u, t, eu), ut)))
      +hroom = s.hroom_of_h(x, s, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)
      +hchs_all = HpC.cnt.h.chs(x, s, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)
      +hchs = P.cp.chs_head_ok(ce, es, chs, x, s, hchs_all)
      +hclnat = s.cl_to_nat(x, s, L, rs, fs, ce, es, chs, hs)
      +hjlt = s.lt_to_len(F2, cl, List.length(&2, A.Ag, es), hlt, hclnat)
      +hr12_s2 : {Lg.Reg(S2, 12n) == Some{U32.from_nat(j)} : Maybe<&2, U32>} =
        %Equal.sym(U32, U32.from_nat(j), F2, Z.from.to(F2)) : {Lg.Reg(S2, 12n) == Some{_} : Maybe<&2, U32>}
        {==}
      +hr13_s2 : {Lg.Reg(S2, 13n) == Some{ce} : Maybe<&2, U32>} = {==}
      +hd_12_13 : {Nat.is_eq(12n, 13n) == False{} : Bool} = {==}
      +hchs_S2 = Equal.trans(Bool, Hp.Chs([Hp.Ch{ce, es}], x, S2), Hp.Chs([Hp.Ch{ce, es}], x, s), True{},
        P.cp.chs_with_regs([Hp.Ch{ce, es}], x, s, Lg.St.regs(S2)), hchs)
      -Qf = {sx => P.cp.FPost(x, s, L, rs, fs, chs, t, ce, es, sx) : Cr.Cir.State -> Type}
      +loc = R.Nth(j, cells, ce)
      +Sn = R.Nth.st(S2, 12n, 13n, loc)
      +locv = Hp.Fd(2n, cells, loc)
      +hle0b = HpV.view.nat.le_from_T(0n, b, N.le_zero(b))
      +local_stmt = Mc.M.do([Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(13n))), Mc.M.inc(3n)])
      -Qnth = {sx => Lg.Tot.go(funcs, True{}, local_stmt, sx, b, Qf, Lg.No) : Cr.Cir.State -> Type}
      +hhhvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, s, locv, 0n), u), Hp.V.rc(U32.to_nat(Lg.St.next(s)), cells, locv, 0n), hheldat)
      +hhhrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, s, locv, 0n), u), Hp.V.rc(U32.to_nat(Lg.St.next(s)), cells, locv, 0n), hheldat)
      +hheld_l = K.bool.and_i(Hp.V.in(x, s, L, locv), Hp.V.is(Hp.V.at(x, s, locv, 0n), u), hinl, hhhvis)
      +hsub = s.env_sub_get(es, j, u, eget)
      +hcan = s.canon_of_held_at(x, s, locv, 0n, u, hheldat)
      +am_tv = s.am_copy_of_term_eq(t, Bk.Term.Var{j}, es, et)
      +am_vu = s.am_copy_var_eq(es, j, u, hsub, hcan)
      +heu = Equal.sym(Bk.Term, A.AM.copy(t, es), u, Equal.trans(Bk.Term, A.AM.copy(t, es), A.AM.copy(Bk.Term.Var{j}, es), u, am_tv, am_vu))
      +rest_nth = Mc.M.do([Mc.M.nth_in(12n, 13n), Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(13n))), Mc.M.inc(3n)])
      +ev13 = P.cp.eval_reg_eq(True{}, 1n, S1, ce, {==})
      +h13 : {Nat.is_lt(13n, Lg.St.nregs(S1)) == True{} : Bool} = {==}
      Lg.tot.seq.go(funcs, True{}, Mc.M.set(13n, Mc.M.g(1n)), rest_nth, S1, b, Qf, Lg.No,
        Lg.tot.of_wp.go(funcs, True{}, Mc.M.set(13n, Mc.M.g(1n)), S1, b,
          h => y => Lg.Tot.go(funcs, True{}, rest_nth, y, b, Qf, Lg.No), Lg.No,
          P.cp.wp_set(funcs, True{}, 13n, Mc.M.g(1n), S1, b,
            h => y => Lg.Tot.go(funcs, True{}, rest_nth, y, b, Qf, Lg.No), Lg.No,
            ce, ev13, h13,
            Lg.tot.seq.go(funcs, True{}, Mc.M.nth_in(12n, 13n), local_stmt, S2, b, Qf, Lg.No,
              Lg.tot.wk.go(funcs, True{}, Mc.M.nth_in(12n, 13n), S2, 0n, b,
                sx => {sx == Sn : Cr.Cir.State}, Qnth, Lg.No, Lg.No, hle0b,
                sx => eqSn => (
                  %Equal.sym(Cr.Cir.State, sx, Sn, eqSn) :
                    Lg.Tot.go(funcs, True{}, local_stmt, _, b, Qf, Lg.No)
                  s.local_tail(funcs, x, s, L, rs, fs, chs, t, ce, es, Sn, b, loc, locv, u,
                    {==}, {==}, hcellarg, {==}, {==}, hs, hheld_l, hhhrc, halll, hb, heu, hroom)),
                k => sx => h => h,
                R.nth.spec(funcs, True{}, x, S2, 12n, 13n, ce, es, j, hd_12_13, hchs_S2, hr13_s2, hr12_s2, hjlt))))))

def s.var_true(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 0 : U32},
  +hlt: {U32.is_lt(Hp.Fd(2n, Lg.St.cells(st), c), U32.from_nat(List.length(&2, A.Ag, es))) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, s.then_body(), s.S1(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es))), b,
    st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +f2 = Hp.Fd(2n, Lg.St.cells(st), c)
  +cl = U32.from_nat(List.length(&2, A.Ag, es))
  +hcl = s.cl_to_nat(x, st, L, rs, fs, ce, es, chs, hs)
  +hle = Z.lt.of(f2, cl, hlt)
  +hle2 = N.le_rw_r(1n+U32.to_nat(f2), U32.to_nat(cl), List.length(&2, A.Ag, es), hcl, hle)
  +hj = P.cp.nat_lt_of_le_succ(U32.to_nat(f2), List.length(&2, A.Ag, es), hle2)
  s.var_true_e(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hcell, hall, hb, hfv, htg, hlt,
    s.chain_elem(es, U32.to_nat(f2), x, st, L, rs, fs, chs, ce, hs, hj))

# =============================================================================
# Section 6: Poison node and H lemmas
# =============================================================================

def s.no_le_10(h: N.Le(1n, 0n)) -> Empty:
  h

def s.to_nat_pos.c(c: Cmp, +a: U32, +hz: {Cmp.is_eq(c) == False{} : Bool},
  hrel: N.Rel(c, U32.to_nat(a), U32.to_nat(0))) -> N.Le(1n, U32.to_nat(a)):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n, U32.to_nat(a)), hrel)
    case EQ{}:
      K.bool.tf(N.Le(1n, U32.to_nat(a)), hz)
    case GT{}:
      N.le_rw_l(Nat.add(1n, 0n), 1n, U32.to_nat(a), N.add_zero(1n), hrel)

def s.to_nat_pos(+a: U32, +hz: {U32.is_zero(a) == False{} : Bool}) -> N.Le(1n, U32.to_nat(a)):
  s.to_nat_pos.c(U32.cmp(a, 0), a, hz, N.U32.rel(a, 0))

def s.succ_pred_add(n: Nat, h: N.Le(1n, n)) -> {Nat.add(1n, Nat.sub(n, 1n)) == n : Nat}:
  match n:
    case 0n:
      Empty.absurd({Nat.add(1n, Nat.sub(0n, 1n)) == 0n : Nat}, h)
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.add(1n, z), Nat.sub(p, 0n), p, P.cp.nat_sub_zero(p))

def s.get_set_same(+m: Cr.Cir.Cells, +i: U32, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, i, v), i) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, i, v), i),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(i, i), v, Cr.Cir.Cells.get(m, i)), v,
    Lg.cells.get_set(m, i, v, i),
    s.pick_t(Cr.Cir.Cell, U32.is_eq(i, i), v, Cr.Cir.Cells.get(m, i), P.cp.u32_eq_refl(i)))

def s.fd_set_same(+m: Cr.Cir.Cells, +i: U32, +v: Cr.Cir.Cell, +k: Nat) ->
  {Hp.Fd(k, Cr.Cir.Cells.set(m, i, v), i) == Cr.Cir.Cell.get(k, v) : U32}:
  Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(k, z), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, i, v), i), v, s.get_set_same(m, i, v))

def s.tbl_mask_zero() -> {Hs.Tbl.mask(0) == 0 : U32}:
  {==}

def s.mask_zero_of_f0(+m: Cr.Cir.Cells, +c: U32, +ef0: {Hp.Fd(0n, m, c) == 0 : U32}) ->
  {Hp.V.mask(m, c) == 0 : U32}:
  +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m, c), 0, ef0)
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), 0, ef0)
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, efl) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
  %Equal.sym(U32, Hp.Tg(m, c), 0, etg) :
    {Bool.pick(U32, False{}, U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(_)) == 0 : U32}
  s.tbl_mask_zero()

def s.ptrs_zero_of_f0(+m: Cr.Cir.Cells, +c: U32, +ef0: {Hp.Fd(0n, m, c) == 0 : U32}) ->
  {Hp.Ptrs(m, c) == [] : List<&2, U32>}:
  +emk = s.mask_zero_of_f0(m, c, ef0)
  %Equal.sym(U32, Hp.V.mask(m, c), 0, emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) == [] : List<&2, U32>}
  {==}

# -----------------------------------------------------------------------------
# Section 6B: H invariance under changing pages and registers (same heap, same
# length, same sp)
# -----------------------------------------------------------------------------

def s.alt(+st: Cr.Cir.State, +pg: U32, +regs: List<&2, U32>) -> Cr.Cir.State:
  Cr.Cir.State{regs, Lg.St.cells(st), Lg.St.free(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st),
    pg, Lg.St.limit(st), Lg.St.input(st), Lg.St.out(st), Lg.St.outn(st)}

def s.part_unfold(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Part(x, st, L) == Hp.Part.of(Hp.V.free(st), x, st, L) : Bool}:
  {==}

def s.alt_sp(st: Cr.Cir.State, +pg: U32, caller: Cr.Cir.State) ->
  {Lg.St.reg(s.alt(st, pg, Lg.St.regs(caller)), Mc.R.sp()) == Lg.St.reg(caller, Mc.R.sp()) : U32}:
  match st caller:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.h_alt_T(+x: Hp.Cx, +st: Cr.Cir.State, +pg: U32, +regs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hlen: {List.length(&2, U32, regs) == List.length(&2, U32, Lg.St.regs(st)) : Nat},
  +hsp: {Lg.St.reg(s.alt(st, pg, regs), Mc.R.sp()) == Lg.St.reg(st, Mc.R.sp()) : U32},
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, s.alt(st, pg, regs), L, rs, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{regs0, cells, free, next, first, image, pages, limit, input, out, outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs0, cells, free, next, first, image, pages, limit, input, out, outn}
      +s1 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pg, limit, input, out, outn}
      +hroom = HpC.cnt.h.room(x, s0, L, rs, fs, chs, h)
      +hcnt = HpC.cnt.h.cnt(x, s0, L, rs, fs, chs, h)
      +hclo = HpC.cnt.h.clo(x, s0, L, rs, fs, chs, h)
      +hrts = HpC.cnt.h.rts(x, s0, L, rs, fs, chs, h)
      +hfrs = HpC.cnt.h.frs(x, s0, L, rs, fs, chs, h)
      +hchs = HpC.cnt.h.chs(x, s0, L, rs, fs, chs, h)
      +hcov = HpC.cnt.h.cov(x, s0, L, rs, fs, chs, h)
      +hpart = K.bool.and_l(Hp.Part(x, s0, L), Hp.Fix(x, s0), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hroom)
      +efree : {Hp.V.free(s1) == Hp.V.free(s0) : Maybe<&2, List<&2, U32>>} = {==}
      +ep1 = Equal.cong(Maybe<&2, List<&2, U32>>, Bool, r => Hp.Part.of(r, x, s1, L), Hp.V.free(s1), Hp.V.free(s0), efree)
      +ep2 = HpC.cnt.set.part_of(Hp.V.free(s0), x, s0, s1, L, {==})
      +ep3 = Equal.cong(Maybe<&2, List<&2, U32>>, Bool, r => Hp.Part.of(r, x, s0, L), Hp.V.free(s0), Hp.V.free(s1), Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s1), Hp.V.free(s0), efree))
      +epart = Equal.trans(Bool, Hp.Part(x, s1, L), Hp.Part.of(Hp.V.free(s1), x, s1, L), Hp.Part(x, s0, L),
        s.part_unfold(x, s1, L),
        Equal.trans(Bool, Hp.Part.of(Hp.V.free(s1), x, s1, L), Hp.Part.of(Hp.V.free(s0), x, s1, L), Hp.Part(x, s0, L),
          ep1,
          Equal.trans(Bool, Hp.Part.of(Hp.V.free(s0), x, s1, L), Hp.Part.of(Hp.V.free(s0), x, s0, L), Hp.Part(x, s0, L),
            ep2,
            Equal.sym(Bool, Hp.Part(x, s0, L), Hp.Part.of(Hp.V.free(s0), x, s0, L), s.part_unfold(x, s0, L)))))
      +hpart2 = Equal.trans(Bool, Hp.Part(x, s1, L), Hp.Part(x, s0, L), True{}, epart, hpart)
      +hfix2 = {(%Equal.sym(Nat, List.length(&2, U32, regs), List.length(&2, U32, regs0), hlen) :
          {Hp.ImgOK(x, cells) && U32.is_eq(Hp.Cx.im(x), image) && U32.is_eq(Hp.Cx.fi(x), first) &&
            U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, 268435456) &&
            Nat.is_eq(_, Mc.Mach.regs()) && U32.is_zero(outn) && Hp.V.no_out(out) &&
            (U32.is_zero(free) || Cr.Cir.is_cell(free, image, first, next)) == True{} : Bool}; hfix) :
        {Hp.Fix(x, s1) == True{} : Bool}}
      +hroom2 = K.bool.and_i(Hp.Part(x, s1, L), Hp.Fix(x, s1), hpart2, hfix2)
      +hclo2 = {(%Equal.sym(Bool, Hp.Clo(x, s1, L), Hp.Clo(x, s0, L), HpC.cnt.set.clo(L, x, s0, s1, L, {==})) :
          {_ == True{} : Bool}; hclo) : {Hp.Clo(x, s1, L) == True{} : Bool}}
      +hrts2 = {(%Equal.sym(Bool, Hp.Rts(rs, x, s1), Hp.Rts(rs, x, s0),
          HpC.cnt.set.rts(rs, x, s0, s1, {==}, {==}, {==}, {==})) :
          {_ == True{} : Bool}; hrts) : {Hp.Rts(rs, x, s1) == True{} : Bool}}
      +hfrs2 = {(%Equal.sym(U32, Lg.St.reg(s1, Mc.R.sp()), Lg.St.reg(s0, Mc.R.sp()), hsp) :
          {Hp.Frs.go(fs, x, s1, _) && Hp.V.nodup(Hp.Frs.nodes(fs, cells, _)) == True{} : Bool};
          (%Equal.sym(Bool, Hp.Frs.go(fs, x, s1, Lg.St.reg(s0, Mc.R.sp())), Hp.Frs.go(fs, x, s0, Lg.St.reg(s0, Mc.R.sp())),
            HpC.cnt.set.frs_go(fs, x, s0, s1, Lg.St.reg(s0, Mc.R.sp()), {==}, {==}, {==}, {==})) :
            {_ && Hp.V.nodup(Hp.Frs.nodes(fs, cells, Lg.St.reg(s0, Mc.R.sp()))) == True{} : Bool}; hfrs)) :
        {Hp.Frs(fs, x, s1) == True{} : Bool}}
      +hchs2 = {(%Equal.sym(Bool, Hp.Chs.all(chs, x, s1), Hp.Chs.all(chs, x, s0),
          HpC.cnt.set.chs_all(chs, x, s0, s1, {==}, {==}, {==}, {==})) :
          {_ && Hp.V.nodup(Hp.Chs.nodes(chs, cells)) == True{} : Bool}; hchs) :
        {Hp.Chs(chs, x, s1) == True{} : Bool}}
      +eheld = HpC.cnt.set.held(s0, s1, rs, fs, chs, {==}, {==}, hsp)
      +hcov2 = {(%Equal.sym(List<&2, U32>, Hp.V.held(s1, rs, fs, chs), Hp.V.held(s0, rs, fs, chs), eheld) :
          {Hp.Cov.go(L, cells, _) && Hp.V.all.in(_, x, s1, L) && Nat.is_le(Hp.V.stat(L, cells), 6144n) == True{} : Bool};
          (%Equal.sym(Bool, Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s1, L), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L),
            HpC.cnt.set.all_in(Hp.V.held(s0, rs, fs, chs), x, s0, s1, L, {==})) :
            {Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)) && _ && Nat.is_le(Hp.V.stat(L, cells), 6144n) == True{} : Bool}; hcov)) :
        {Hp.Cov(x, s1, L, rs, fs, chs) == True{} : Bool}}
      HpC.cnt.h.mk(x, s1, L, rs, fs, chs, hroom2, hcnt, hclo2, hrts2, hfrs2, hchs2, hcov2)
def s.state_eq(+regs1: List<&2, U32>, +cells1: Cr.Cir.Cells, +free1: U32, +next1: U32, +first1: U32,
  +image1: U32, +pages1: U32, +limit1: U32, +input1: List<&2, Word(8n)>, +out1: List<&2, Word(8n)>,
  +outn1: U32, +regs2: List<&2, U32>, +cells2: Cr.Cir.Cells, +free2: U32, +next2: U32,
  +first2: U32, +image2: U32, +pages2: U32, +limit2: U32, +input2: List<&2, Word(8n)>,
  +out2: List<&2, Word(8n)>, +outn2: U32, +eregs: {regs1 == regs2 : List<&2, U32>}, +ecells: {cells1 == cells2 : Cr.Cir.Cells}, +efree: {free1 == free2 : U32},
  +enext: {next1 == next2 : U32}, +efirst: {first1 == first2 : U32}, +eimage: {image1 == image2 : U32}, +epages: {pages1 == pages2 : U32}, +elimit: {limit1 == limit2 : U32},
  +einput: {input1 == input2 : List<&2, Word(8n)>}, +eout: {out1 == out2 : List<&2, Word(8n)>}, +eoutn: {outn1 == outn2 : U32}) ->
  {Cr.Cir.State{regs1,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2} : Cr.Cir.State}:
  +s0 : {Cr.Cir.State{regs1,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1}, regs1, regs2, eregs)
  +s1 : {Cr.Cir.State{regs2,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{regs2,z,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1}, cells1, cells2, ecells)
  +s2 : {Cr.Cir.State{regs2,cells2,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next1,first1,image1,pages1,limit1,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(U32, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,z,next1,first1,image1,pages1,limit1,input1,out1,outn1}, free1, free2, efree)
  +s3 : {Cr.Cir.State{regs2,cells2,free2,next1,first1,image1,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first1,image1,pages1,limit1,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(U32, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,z,first1,image1,pages1,limit1,input1,out1,outn1}, next1, next2, enext)
  +s4 : {Cr.Cir.State{regs2,cells2,free2,next2,first1,image1,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image1,pages1,limit1,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(U32, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,next2,z,image1,pages1,limit1,input1,out1,outn1}, first1, first2, efirst)
  +s5 : {Cr.Cir.State{regs2,cells2,free2,next2,first2,image1,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages1,limit1,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(U32, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,next2,first2,z,pages1,limit1,input1,out1,outn1}, image1, image2, eimage)
  +s6 : {Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages1,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit1,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(U32, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,z,limit1,input1,out1,outn1}, pages1, pages2, epages)
  +s7 : {Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit1,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input1,out1,outn1} : Cr.Cir.State} =
    Equal.cong(U32, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,z,input1,out1,outn1}, limit1, limit2, elimit)
  +s8 : {Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input1,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out1,outn1} : Cr.Cir.State} =
    Equal.cong(List<&2, Word(8n)>, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,z,out1,outn1}, input1, input2, einput)
  +s9 : {Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out1,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn1} : Cr.Cir.State} =
    Equal.cong(List<&2, Word(8n)>, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,z,outn1}, out1, out2, eout)
  +s10 : {Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn1} == Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2} : Cr.Cir.State} =
    Equal.cong(U32, Cr.Cir.State, z => Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,z}, outn1, outn2, eoutn)
  Equal.trans(Cr.Cir.State, Cr.Cir.State{regs1,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s0, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells1,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s1, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free1,next1,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next1,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s2, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free2,next1,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s3, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free2,next2,first1,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s4, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free2,next2,first2,image1,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s5, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages1,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s6, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit1,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s7, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input1,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s8, Equal.trans(Cr.Cir.State, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out1,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn1}, Cr.Cir.State{regs2,cells2,free2,next2,first2,image2,pages2,limit2,input2,out2,outn2}, s9, s10))))))))))

# -----------------------------------------------------------------------------
# Section 6D: Poison node, allocation equality, and arithmetic helpers
# -----------------------------------------------------------------------------

def s.am_copy_var_poison(+es: List<&2, A.Ag>, +j: Nat,
  +hp: {Nat.is_le(List.length(&2, A.Ag, es), j) == True{} : Bool}) ->
  {A.AM.copy(Bk.Term.Var{j}, es) == Bk.Term.Var{0n} : Bk.Term}:
  +hpN = N.toLe(List.length(&2, A.Ag, es), j, hp)
  +hp1 = N.le_rw_r(List.length(&2, A.Ag, es), j, Nat.sub(j, 0n),
    Equal.sym(Nat, Nat.sub(j, 0n), j, P.cp.nat_sub_zero(j)), hpN)
  +hle0B = P.cp.fromT(Nat.is_le(0n, j), N.le_zero(j))
  +hp1B = P.cp.fromT(Nat.is_le(List.length(&2, A.Ag, es), Nat.sub(j, 0n)), hp1)
  +hlen = P.cp.ag_terms_len(es)
  +hcan = P.cp.canon_subst_var_poison(j, A.Ag.terms(es), 0n, hle0B,
    (%Equal.sym(Nat, List.length(&2, Bk.Term, A.Ag.terms(es)), List.length(&2, A.Ag, es), hlen) :
      {Nat.is_le(_, Nat.sub(j, 0n)) == True{} : Bool}; hp1B))
  +e1 : {A.AM.copy(Bk.Term.Var{j}, es) == C.Canon.term(El.Term.subst(Bk.Term.Var{j}, A.Ag.terms(es), 0n), 0n) : Bk.Term} = {==}
  Equal.trans(Bk.Term, A.AM.copy(Bk.Term.Var{j}, es), C.Canon.term(El.Term.subst(Bk.Term.Var{j}, A.Ag.terms(es), 0n), 0n), Bk.Term.Var{0n}, e1, hcan)

def s.poison_held_at(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hpos: {U32.is_zero(Lg.St.next(st)) == False{} : Bool},
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), c) == 0 : U32},
  +hf2: {Hp.Fd(2n, Lg.St.cells(st), c) == 0 : U32},
  +hf3: {Hp.Fd(3n, Lg.St.cells(st), c) == 0 : U32}) ->
  {Hp.V.held.at(x, st, c, 0n, Bk.Term.Var{0n}) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +g = U32.to_nat(Lg.St.next(st))
  +hle1 = s.to_nat_pos(Lg.St.next(st), hpos)
  +f = Nat.sub(g, 1n)
  +eadd = s.succ_pred_add(g, hle1)
  P.cp.pair_use(
    {Hp.V.tm(1n+f, x, m, c, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>},
    {Hp.V.rc(1n+f, m, c, 0n) == True{} : Bool},
    {Hp.V.held.at(x, st, c, 0n, Bk.Term.Var{0n}) == True{} : Bool},
    P.cp.view_poison(f, x, m, c, 0n, hnz, hf0, hf2, hf3),
    etm1 => hrc1 => (
      +eg = Equal.sym(Nat, Nat.add(1n, f), g, eadd)
      +etm = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, c, 0n), Hp.V.tm(1n+f, x, m, c, 0n), Some{Bk.Term.Var{0n}},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, 0n), g, 1n+f, eg), etm1)
      +hvis1 = Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, Bk.Term.Var{0n}), Hp.V.at(x, st, c, 0n), Some{Bk.Term.Var{0n}}, etm)
      +hvis = Equal.trans(Bool, Hp.V.is(Hp.V.at(x, st, c, 0n), Bk.Term.Var{0n}), Hp.V.is(Some{Bk.Term.Var{0n}}, Bk.Term.Var{0n}), True{},
        hvis1, C.term.is_eq_refl(Bk.Term.Var{0n}))
      +hrc = Equal.trans(Bool, Hp.V.rc(g, m, c, 0n), Hp.V.rc(1n+f, m, c, 0n), True{},
        Equal.cong(Nat, Bool, z => Hp.V.rc(z, m, c, 0n), g, 1n+f, eg), hrc1)
      K.bool.and_i(Hp.V.is(Hp.V.at(x, st, c, 0n), Bk.Term.Var{0n}), Hp.V.rc(g, m, c, 0n), hvis, hrc)))

def s.poison_node_ok(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +hpos: {U32.is_zero(Lg.St.next(st)) == False{} : Bool},
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), c) == 0 : U32},
  +hf2: {Hp.Fd(2n, Lg.St.cells(st), c) == 0 : U32},
  +hf3: {Hp.Fd(3n, Lg.St.cells(st), c) == 0 : U32}) ->
  {R.Node.ok(x, st, c, [], Bk.Term.Var{0n}) == True{} : Bool}:
  +hh = s.poison_held_at(x, st, c, hnz, hpos, hf0, hf2, hf3)
  +ep = s.ptrs_zero_of_f0(Lg.St.cells(st), c, hf0)
  +he = Equal.trans(Bool, R.Cells.is_eq([], Hp.Ptrs(Lg.St.cells(st), c)), R.Cells.is_eq([], []), True{},
    Equal.cong(List<&2, U32>, Bool, z => R.Cells.is_eq([], z), Hp.Ptrs(Lg.St.cells(st), c), [], ep), {==})
  K.bool.and_i(Hp.V.held.at(x, st, c, 0n, Bk.Term.Var{0n}), R.Cells.is_eq([], Hp.Ptrs(Lg.St.cells(st), c)), hh, he)

def s.le_one_add(+n: Nat) -> N.Le(1n, Nat.add(1n, n)):
  N.le_add_r(1n, n)

def s.bytes_budget_le(+x: Hp.Cx, +L: List<&2, U32>, +t: Bk.Term, +es: List<&2, A.Ag>) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), R.Copy.budget(x, L, t, es)) == True{} : Bool}:
  +n = List.length(&2, U32, L)
  +c = R.Copy.cells(t)
  +h1 = N.le_succ_add(n)
  +h2 = N.add_mono(n, n, 1n, 1n+c, N.le_refl(n), s.le_one_add(c))
  +hle = N.le_trans(1n+n, Nat.add(n, 1n), Nat.add(n, 1n+c), h1, h2)
  +hadd = N.add_mono(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Hp.Cx.fi(x)), 1n+n, Nat.add(n, 1n+c), N.le_refl(U32.to_nat(Hp.Cx.fi(x))), hle)
  +hmul = N.mul_mono_r(16n, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+n), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.add(n, 1n+c)), hadd)
  P.cp.fromT(Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+n), I.Cells.bytes(Hp.Cx.fi(x), Nat.add(n, 1n+c))), hmul)

# -----------------------------------------------------------------------------
# Section 6E: misc helpers for the poison allocation
# -----------------------------------------------------------------------------

def s.make_input(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.input(R.Make.st(st, r, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{regs, cells, +free, next, first, image, pages, limit, +input, out, outn}:
      +st0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.input(R.Make.st.of(U32.is_zero(free), st0, r, v)) == input : List<&2, Word(8n)>},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
          {Lg.St.input(R.Make.st.of(_, st0, r, v)) == input : List<&2, Word(8n)>}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
          {Lg.St.input(R.Make.st.of(_, st0, r, v)) == input : List<&2, Word(8n)>}; {==}))

def s.counted_of_f0(+m: Cr.Cir.Cells, +c: U32, +hf0: {Hp.Fd(0n, m, c) == 0 : U32}) ->
  {Hp.V.counted(m, c) == True{} : Bool}:
  +etg0 = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, c), 0, hf0)
  +etg = Equal.trans(U32, Hp.Tg(m, c), U32.and(Hp.Fd(0n, m, c), 63), 0, {==}, etg0)
  +hlt = Equal.trans(Bool, U32.is_lt(Hp.Tg(m, c), 25), U32.is_lt(0, 25), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m, c), 0, etg), {==})
  +efls = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m, c), 0, hf0)
  +hnss : {Hp.Fl(m, c, Mc.F.static()) == False{} : Bool} = efls
  +hns = K.bool.not_f(Hp.Fl(m, c, Mc.F.static()), hnss)
  +eflb = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m, c), 0, hf0)
  +hnbs : {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool} = eflb
  +hnb = K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hnbs)
  K.bool.and_i(U32.is_lt(Hp.Tg(m, c), 25) && Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())),
    K.bool.and_i(U32.is_lt(Hp.Tg(m, c), 25), Bool.not(Hp.Fl(m, c, Mc.F.static())), hlt, hns), hnb)

def s.size_pos(t: Bk.Term) -> N.Le(1n, Pg.Term.size(t)):
  match t:
    case Bk.Term.Var{_}:
      N.le_refl(1n)
    case Bk.Term.Ref{_}:
      N.le_refl(1n)
    case Bk.Term.Ann{x, T}:
      s.le_one_add(Nat.add(Pg.Term.size(x), Pg.Term.size(T)))
    case Bk.Term.Let{_, v, f}:
      s.le_one_add(Nat.add(Pg.Term.size(v), Pg.Term.size(f)))
    case Bk.Term.Typ{q}:
      s.le_one_add(Pg.Term.size(q))
    case Bk.Term.Min{a, b}:
      s.le_one_add(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, A, B}:
      s.le_one_add(Nat.add(Pg.Term.size(A), Pg.Term.size(B)))
    case Bk.Term.Lam{_, f}:
      s.le_one_add(Pg.Term.size(f))
    case Bk.Term.App{_, f, x}:
      s.le_one_add(Nat.add(Pg.Term.size(f), Pg.Term.size(x)))
    case Bk.Term.Sig{_, A, B}:
      s.le_one_add(Nat.add(Pg.Term.size(A), Pg.Term.size(B)))
    case Bk.Term.Tup{_, a, b}:
      s.le_one_add(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{h}:
      s.le_one_add(Pg.Term.size(h))
    case Bk.Term.Enu{_}:
      N.le_refl(1n)
    case Bk.Term.Lab{_}:
      N.le_refl(1n)
    case Bk.Term.Mat{_, h, m}:
      s.le_one_add(Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
    case Bk.Term.Efq{}:
      N.le_refl(1n)
    case Bk.Term.Eql{a, b, T}:
      s.le_one_add(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(T))))
    case Bk.Term.Rfl{}:
      N.le_refl(1n)
    case Bk.Term.Rwt{e, P, f}:
      s.le_one_add(Nat.add(Pg.Term.size(e), Nat.add(Pg.Term.size(P), Pg.Term.size(f))))

def s.mul3_eq(n: Nat) -> {Nat.mul(3n, n) == Nat.add(n, Nat.add(n, n)) : Nat}:
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(n, z), Nat.add(n, 0n), n, N.add_zero(n))
  Equal.cong(Nat, Nat, z => Nat.add(n, z), Nat.add(n, Nat.add(n, 0n)), Nat.add(n, n), e1)

def s.mul3_ge2(+n: Nat, +h: N.Le(1n, n)) -> N.Le(2n, Nat.mul(3n, n)):
  +hnn = N.add_mono(1n, n, 1n, n, h, h)
  +hadd = N.le_add_l(n, Nat.add(n, n))
  +hle = N.le_trans(2n, Nat.add(n, n), Nat.add(n, Nat.add(n, n)), hnn, hadd)
  N.le_rw_r(2n, Nat.add(n, Nat.add(n, n)), Nat.mul(3n, n), Equal.sym(Nat, Nat.mul(3n, n), Nat.add(n, Nat.add(n, n)), s.mul3_eq(n)), hle)

def s.half_pos(m: Nat, h: N.Le(2n, m)) -> N.Le(1n, R.Half(m)):
  match m:
    case 0n:
      Empty.absurd(N.Le(1n, R.Half(0n)), h)
    case 1n:
      Empty.absurd(N.Le(1n, R.Half(1n)), h)
    case 2n+p:
      s.le_one_add(R.Half(p))

def s.cells_ge1(+t: Bk.Term) -> N.Le(1n, R.Copy.cells(t)):
  s.half_pos(Nat.mul(3n, Pg.Term.size(t)), s.mul3_ge2(Pg.Term.size(t), s.size_pos(t)))

# -----------------------------------------------------------------------------
# Section 7: The Var-root false branch (poison)
# -----------------------------------------------------------------------------

def s.S1t(+st: Cr.Cir.State, +c: U32, +ce: U32, +es: List<&2, A.Ag>) -> Cr.Cir.State:
  s.S1(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es)))

def s.hw_n_mono(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +n1: Nat, +n2: Nat,
  +h: {Nat.is_le(n1, n2) == True{} : Bool},
  +hw: {R.Hw(st, st2, fi, n1) == True{} : Bool}) ->
  {R.Hw(st, st2, fi, n2) == True{} : Bool}:
  +a = U32.to_nat(Lg.St.next(st))
  +b = U32.to_nat(Lg.St.next(st2))
  +c = U32.to_nat(fi)
  +hbase = N.toLe(b, Nat.max(a, Nat.add(c, n1)), hw)
  +hle = N.toLe(n1, n2, h)
  +hadd = N.add_mono(c, c, n1, n2, N.le_refl(c), hle)
  +h2L = N.le_trans(Nat.add(c, n1), Nat.add(c, n2), Nat.max(a, Nat.add(c, n2)), hadd, PR.pr.nat_le_max_r(a, Nat.add(c, n2)))
  +h2b = P.cp.fromT(Nat.is_le(Nat.add(c, n1), Nat.max(a, Nat.add(c, n2))), h2L)
  +h1b = P.cp.fromT(Nat.is_le(a, Nat.max(a, Nat.add(c, n2))), PR.pr.nat_le_max_l(a, Nat.add(c, n2)))
  +hmaxb = P.cp.nat_max_lub(a, Nat.add(c, n1), Nat.max(a, Nat.add(c, n2)), h1b, h2b)
  +hmax = N.toLe(Nat.max(a, Nat.add(c, n1)), Nat.max(a, Nat.add(c, n2)), hmaxb)
  PR.pr.nat_le_from_T(b, Nat.max(a, Nat.add(c, n2)), N.le_trans(b, Nat.max(a, Nat.add(c, n1)), Nat.max(a, Nat.add(c, n2)), hbase, hmax))

def s.len1_le_add_cells(+L: List<&2, U32>, +t: Bk.Term) ->
  {Nat.is_le(1n+List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))) == True{} : Bool}:
  +n = List.length(&2, U32, L)
  +hc = s.cells_ge1(t)
  +h1 = N.le_succ_add(n)
  +h2 = N.add_mono(n, n, 1n, 1n+R.Copy.cells(t), N.le_refl(n), N.le_succ(1n, R.Copy.cells(t), hc))
  +hN = N.le_trans(1n+n, Nat.add(n, 1n), Nat.add(n, 1n+R.Copy.cells(t)), h1, h2)
  P.cp.fromT(Nat.is_le(1n+n, Nat.add(n, 1n+R.Copy.cells(t))), hN)

def s.var_false_k(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 0 : U32},
  +hge: {U32.is_lt(Hp.Fd(2n, Lg.St.cells(st), c), U32.from_nat(List.length(&2, A.Ag, es))) == False{} : Bool},
  +st2: Cr.Cir.State, +nc: U32,
  +hregs: {Lg.St.regs(st2) == List.set(&2, U32, Lg.St.regs(s.S1t(st, c, ce, es)), 3n, nc) : List<&2, U32>},
  +hcells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(s.S1t(st, c, ce, es)), nc, Cr.Cir.Cell{0, 1, 0, 0}) : Cr.Cir.Cells},
  +hroom2: {Hp.Room(x, P.cp.with_regs(st2, Lg.St.regs(st)), Con{nc, L}) == True{} : Bool},
  +hfresh: {K.Mem(L, nc) == False{} : Bool},
  +hown: {Hp.V.own(x, P.cp.with_regs(st2, Lg.St.regs(st)), nc) == True{} : Bool},
  +hagr: {Hp.Agree(L, Lg.St.cells(s.S1t(st, c, ce, es)), Lg.St.cells(st2)) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(s.S1t(st, c, ce, es)), Lg.St.next(st2)) == True{} : Bool},
  +hhw: {R.Hw(s.S1t(st, c, ce, es), st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(st2), R.Stat(s.S1t(st, c, ce, es))) == True{} : Bool},
  +hfix: {Lg.St.fixed(st2) == Lg.St.fixed(s.S1t(st, c, ce, es)) : Lg.St.Fixed},
  +hout: {Lg.St.out(st2) == Lg.St.out(s.S1t(st, c, ce, es)) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st2) == Lg.St.outn(s.S1t(st, c, ce, es)) : U32},
  +hnc: {nc == R.Alloc.cell(s.S1t(st, c, ce, es)) : U32},
  +hfree2: {Lg.St.free(st2) == R.Alloc.free(s.S1t(st, c, ce, es)) : U32},
  +hnext2: {Lg.St.next(st2) == Bool.pick(U32, U32.is_zero(Lg.St.free(s.S1t(st, c, ce, es))), U32.inc(Lg.St.next(s.S1t(st, c, ce, es))), Lg.St.next(s.S1t(st, c, ce, es))) : U32}) ->
  P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2):
  match st st2:
    case Cr.Cir.State{regsO, cellsO, freeO, nextO, firstO, imageO, pagesO, limitO, inputO, outO, outnO} Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}:
      +so : Cr.Cir.State = Cr.Cir.State{regsO, cellsO, freeO, nextO, firstO, imageO, pagesO, limitO, inputO, outO, outnO}
      +s2 : Cr.Cir.State = Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}
      +cl = U32.from_nat(List.length(&2, A.Ag, es))
      +S0 : Cr.Cir.State = Cr.Cir.State{s.reg14(c, ce, cl), cellsO, freeO, nextO, firstO, imageO, pagesO, limitO, inputO, outO, outnO}
      +F2 = Hp.Fd(2n, cellsO, c)
      +S1 : Cr.Cir.State = Lg.St.set(S0, 12n, F2)
      +v : Cr.Cir.Cell = Cr.Cir.Cell{0, 1, 0, 0}
      +stX = R.Make.st(so, 3n, v)
      +nX = R.Alloc.cell(so)
      +Y = P.cp.with_regs(s2, regsO)
      +eS1cells : {Lg.St.cells(S1) == cellsO : Cr.Cir.Cells} = {==}
      +eS1free : {Lg.St.free(S1) == freeO : U32} = {==}
      +eS1next : {Lg.St.next(S1) == nextO : U32} = {==}
      +eS1cell : {R.Alloc.cell(S1) == nX : U32} = {==}
      +eS1afree : {R.Alloc.free(S1) == R.Alloc.free(so) : U32} = {==}
      +hfixS1 : {Lg.St.fixed(S1) == Lg.St.fixed(so) : Lg.St.Fixed} = {==}
      +houtS1 : {Lg.St.out(S1) == Lg.St.out(so) : List<&2, Word(8n)>} = {==}
      +houtnS1 : {Lg.St.outn(S1) == Lg.St.outn(so) : U32} = {==}
      +hfix2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(s2), Lg.St.fixed(S1), Lg.St.fixed(so), hfix, hfixS1)
      +hout2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(s2), Lg.St.out(S1), Lg.St.out(so), hout, houtS1)
      +houtn2 = Equal.trans(U32, Lg.St.outn(s2), Lg.St.outn(S1), Lg.St.outn(so), houtn, houtnS1)
      +hroomO = HpC.cnt.h.room(x, so, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)
      +hfixY = s.fix_of_room(x, Y, Con{nc, L}, hroom2)
      +hrO : {Nat.is_lt(3n, Mc.Mach.regs()) && Bool.not(Nat.is_eq(3n, Mc.R.sp())) == True{} : Bool} = {==}
      +ecellsMake = PR.pr.put_alloc_cells(so, 3n, v)
      +efreeMake = PR.pr.make_free(so, 3n, v)
      +enextMake = PR.pr.make_next(so, 3n, v)
      +efirstMake = PR.pr.make_first(so, 3n, v)
      +eimageMake = PR.pr.make_image(so, 3n, v)
      +elimitMake = PR.pr.make_limit(so, 3n, v)
      +einputMake = s.make_input(so, 3n, v)
      +eoutMake = PR.pr.make_out(so, 3n, v)
      +eoutnMake = PR.pr.make_outn(so, 3n, v)
      +hncX : {nc == nX : U32} = Equal.trans(U32, nc, R.Alloc.cell(S1), nX, hnc, eS1cell)
      +eset1 = Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, nc, v), Lg.St.cells(S1), cellsO, eS1cells)
      +eset2 = Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(cellsO, z, v), nc, nX, hncX)
      +ecellsYT = Equal.trans(Cr.Cir.Cells, cells2, Cr.Cir.Cells.set(Lg.St.cells(S1), nc, v), Lg.St.cells(stX),
        hcells,
        Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(S1), nc, v), Cr.Cir.Cells.set(cellsO, nc, v), Lg.St.cells(stX),
          eset1,
          Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(cellsO, nc, v), Cr.Cir.Cells.set(cellsO, nX, v), Lg.St.cells(stX),
            eset2, Equal.sym(Cr.Cir.Cells, Lg.St.cells(stX), Cr.Cir.Cells.set(cellsO, nX, v), ecellsMake))))
      +efreeYT = Equal.trans(U32, free2, R.Alloc.free(S1), Lg.St.free(stX),
        hfree2,
        Equal.trans(U32, R.Alloc.free(S1), R.Alloc.free(so), Lg.St.free(stX),
          eS1afree, Equal.sym(U32, Lg.St.free(stX), R.Alloc.free(so), efreeMake)))
      +epickNext : {Bool.pick(U32, U32.is_zero(Lg.St.free(S1)), U32.inc(Lg.St.next(S1)), Lg.St.next(S1)) ==
        Bool.pick(U32, U32.is_zero(freeO), U32.inc(nextO), nextO) : U32} = {==}
      +enextYT = Equal.trans(U32, next2,
        Bool.pick(U32, U32.is_zero(Lg.St.free(S1)), U32.inc(Lg.St.next(S1)), Lg.St.next(S1)),
        Lg.St.next(stX), hnext2,
        Equal.trans(U32,
          Bool.pick(U32, U32.is_zero(Lg.St.free(S1)), U32.inc(Lg.St.next(S1)), Lg.St.next(S1)),
          Bool.pick(U32, U32.is_zero(freeO), U32.inc(nextO), nextO),
          Lg.St.next(stX), epickNext, Equal.sym(U32, Lg.St.next(stX),
            Bool.pick(U32, U32.is_zero(freeO), U32.inc(nextO), nextO), enextMake)))
      +efi2 = Equal.cong(Lg.St.Fixed, U32, f => P.cp.fixed_fi(f), Lg.St.fixed(s2), Lg.St.fixed(so), hfix2)
      +eim2 = Equal.cong(Lg.St.Fixed, U32, f => P.cp.fixed_im(f), Lg.St.fixed(s2), Lg.St.fixed(so), hfix2)
      +elm2 = Equal.cong(Lg.St.Fixed, U32, f => P.cp.fixed_lim(f), Lg.St.fixed(s2), Lg.St.fixed(so), hfix2)
      +ein2 = Equal.cong(Lg.St.Fixed, List<&2, Word(8n)>, f => P.cp.fixed_in(f), Lg.St.fixed(s2), Lg.St.fixed(so), hfix2)
      +efirstYT = Equal.trans(U32, first2, firstO, Lg.St.first(stX), efi2, Equal.sym(U32, Lg.St.first(stX), firstO, efirstMake))
      +eimageYT = Equal.trans(U32, image2, imageO, Lg.St.image(stX), eim2, Equal.sym(U32, Lg.St.image(stX), imageO, eimageMake))
      +elimitYT = Equal.trans(U32, limit2, limitO, Lg.St.limit(stX), elm2, Equal.sym(U32, Lg.St.limit(stX), limitO, elimitMake))
      +einputYT = Equal.trans(List<&2, Word(8n)>, input2, inputO, Lg.St.input(stX), ein2, Equal.sym(List<&2, Word(8n)>, Lg.St.input(stX), inputO, einputMake))
      +eoutYT = Equal.trans(List<&2, Word(8n)>, out2, outO, Lg.St.out(stX), hout2, Equal.sym(List<&2, Word(8n)>, Lg.St.out(stX), outO, eoutMake))
      +eoutnYT = Equal.trans(U32, outn2, outnO, Lg.St.outn(stX), houtn2, Equal.sym(U32, Lg.St.outn(stX), outnO, eoutnMake))
      +eYT = s.state_eq(regsO, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2,
        regsO, Lg.St.cells(stX), Lg.St.free(stX), Lg.St.next(stX), Lg.St.first(stX), Lg.St.image(stX), pages2,
        Lg.St.limit(stX), Lg.St.input(stX), Lg.St.out(stX), Lg.St.outn(stX),
        {==}, ecellsYT, efreeYT, enextYT, efirstYT, eimageYT, {==}, elimitYT, einputYT, eoutYT, eoutnYT)
      +enextX2 = Equal.sym(U32, next2, Lg.St.next(stX), enextYT)
      +hn2 = HpC.cnt.fix.nx_le(x, Y, hfixY)
      +hnYeq : {Lg.St.next(Y) == next2 : U32} = {==}
      +hnX = Equal.trans(Bool, U32.is_le(Lg.St.next(stX), 268435456), U32.is_le(next2, 268435456), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, 268435456), Lg.St.next(stX), next2, enextX2),
        Equal.trans(Bool, U32.is_le(next2, 268435456), U32.is_le(Lg.St.next(Y), 268435456), True{},
          Equal.cong(U32, Bool, z => U32.is_le(z, 268435456), next2, Lg.St.next(Y), Equal.sym(U32, Lg.St.next(Y), next2, hnYeq)), hn2))
      +hposY = PR.pr.fix_next_nz(x, Y, hfixY)
      +hposX = Equal.trans(Bool, U32.is_zero(Lg.St.next(stX)), U32.is_zero(next2), False{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.next(stX), next2, enextX2),
        Equal.trans(Bool, U32.is_zero(next2), U32.is_zero(Lg.St.next(Y)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), next2, Lg.St.next(Y), Equal.sym(U32, Lg.St.next(Y), next2, hnYeq)), hposY))
      +hnzY = P.cp.fix_own_nz(x, Y, nc, hfixY, hown)
      +ecnz = Equal.cong(U32, Bool, z => U32.is_zero(z), nc, nX, hncX)
      +hnzX = Equal.trans(Bool, U32.is_zero(nX), U32.is_zero(nc), False{}, Equal.sym(Bool, U32.is_zero(nc), U32.is_zero(nX), ecnz), hnzY)
      +ef0set : {Hp.Fd(0n, Cr.Cir.Cells.set(cellsO, nX, v), nX) == 0 : U32} = s.fd_set_same(cellsO, nX, v, 0n)
      +ef2set : {Hp.Fd(2n, Cr.Cir.Cells.set(cellsO, nX, v), nX) == 0 : U32} = s.fd_set_same(cellsO, nX, v, 2n)
      +ef3set : {Hp.Fd(3n, Cr.Cir.Cells.set(cellsO, nX, v), nX) == 0 : U32} = s.fd_set_same(cellsO, nX, v, 3n)
      +hf0X = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(stX), nX), Hp.Fd(0n, Cr.Cir.Cells.set(cellsO, nX, v), nX), 0,
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, nX), Lg.St.cells(stX), Cr.Cir.Cells.set(cellsO, nX, v), ecellsMake), ef0set)
      +hf2X = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(stX), nX), Hp.Fd(2n, Cr.Cir.Cells.set(cellsO, nX, v), nX), 0,
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, nX), Lg.St.cells(stX), Cr.Cir.Cells.set(cellsO, nX, v), ecellsMake), ef2set)
      +hf3X = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(stX), nX), Hp.Fd(3n, Cr.Cir.Cells.set(cellsO, nX, v), nX), 0,
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, nX), Lg.St.cells(stX), Cr.Cir.Cells.set(cellsO, nX, v), ecellsMake), ef3set)
      +hcntX = s.counted_of_f0(Cr.Cir.Cells.set(cellsO, nX, v), nX, ef0set)
      +hnodeX = s.poison_node_ok(x, stX, nX, hnzX, hposX, hf0X, hf2X, hf3X)
      +hv1 : {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) == True{} : Bool} = {==}
      +hc12 = K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1), Hp.V.counted(Cr.Cir.Cells.set(cellsO, nX, v), nX), hv1, hcntX)
      +hcX = K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(cellsO, nX, v), nX),
        R.Node.ok(x, stX, nX, [], Bk.Term.Var{0n}), hc12, hnodeX)
      +hnew = R.h.node(x, so, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, 3n, v, [], Bk.Term.Var{0n}, hs, hrO, hnX, hcX)
      +eL : {Con{nX, L} == Con{nc, L} : List<&2, U32>} = Equal.cong(U32, List<&2, U32>, z => Con{z, L}, nX, nc, Equal.sym(U32, nc, nX, hncX))
      +eH1 = Equal.cong(List<&2, U32>, Bool,
        z => Hp.H(x, stX, z, Con{Hp.Rt{nX, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        Con{nX, L}, Con{nc, L}, eL)
      +eRt = Equal.cong(U32, Hp.Rt, z => Hp.Rt{z, 0n, Bk.Term.Var{0n}}, nX, nc, Equal.sym(U32, nc, nX, hncX))
      +eRoot = Equal.cong(Hp.Rt, List<&2, Hp.Rt>, z => Con{z, rs}, Hp.Rt{nX, 0n, Bk.Term.Var{0n}}, Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, eRt)
      +eH2 = Equal.cong(List<&2, Hp.Rt>, Bool,
        z => Hp.H(x, stX, Con{nc, L}, z, fs, Con{Hp.Ch{ce, es}, chs}),
        Con{Hp.Rt{nX, 0n, Bk.Term.Var{0n}}, rs}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, eRoot)
      +hHnX_nc = Equal.trans(Bool,
        Hp.H(x, stX, Con{nX, L}, Con{Hp.Rt{nX, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        Hp.H(x, stX, Con{nc, L}, Con{Hp.Rt{nX, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        Hp.H(x, stX, Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        eH1, eH2)
      +hnew_nc = Equal.trans(Bool,
        Hp.H(x, stX, Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        Hp.H(x, stX, Con{nX, L}, Con{Hp.Rt{nX, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        True{}, Equal.sym(Bool,
          Hp.H(x, stX, Con{nX, L}, Con{Hp.Rt{nX, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
          Hp.H(x, stX, Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
          hHnX_nc), hnew)
      +hnrX = PR.pr.make_nregs(so, 3n, v)
      +hlenX : {List.length(&2, U32, regsO) == List.length(&2, U32, Lg.St.regs(stX)) : Nat} =
        Equal.sym(Nat, Lg.St.nregs(stX), Lg.St.nregs(so), hnrX)
      +hspMake = PR.pr.make_sp_reg(x, so, L, 3n, v, hroomO, hrO)
      +hspX : {Lg.St.reg(s.alt(stX, pages2, regsO), Mc.R.sp()) == Lg.St.reg(stX, Mc.R.sp()) : U32} =
        Equal.trans(U32, Lg.St.reg(s.alt(stX, pages2, regsO), Mc.R.sp()), Lg.St.reg(so, Mc.R.sp()),
          Lg.St.reg(stX, Mc.R.sp()), s.alt_sp(stX, pages2, so),
          Equal.sym(U32, Lg.St.reg(stX, Mc.R.sp()), Lg.St.reg(so, Mc.R.sp()), hspMake))
      +hTX = s.h_alt_T(x, stX, pages2, regsO, Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}, hlenX, hspX, hnew_nc)
      +hY0 = Equal.trans(Bool,
        Hp.H(x, Y, Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        Hp.H(x, s.alt(stX, pages2, regsO), Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
        True{},
        Equal.cong(Cr.Cir.State, Bool,
          z => Hp.H(x, z, Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
          Y, s.alt(stX, pages2, regsO), eYT), hTX)
      +j = U32.to_nat(F2)
      +his = s.held_is(x, so, L, c, d0, t, hheld)
      +et = P.cp.vis_inv(Hp.V.at(x, so, c, d0), t, {t == Bk.Term.Var{j} : Bk.Term}, his,
        u => er => eu => (
          +ut = P.cp.vtm_var(U32.to_nat(nextO), x, cellsO, c, d0, u, er, htg, hfv)
          Equal.trans(Bk.Term, t, u, Bk.Term.Var{j}, Equal.sym(Bk.Term, u, t, eu), ut)))
      +hcl = s.cl_to_nat(x, so, L, rs, fs, ce, es, chs, hs)
      +hleN = s.not_lt_to_len_le(F2, U32.from_nat(List.length(&2, A.Ag, es)), List.length(&2, A.Ag, es), hge, hcl)
      +hleB = P.cp.fromT(Nat.is_le(List.length(&2, A.Ag, es), j), hleN)
      +esub1 = s.am_copy_of_term_eq(t, Bk.Term.Var{j}, es, et)
      +eamj = s.am_copy_var_poison(es, j, hleB)
      +ecan : {C.Canon.term(El.Term.subst(Bk.Term.Var{j}, A.Ag.terms(es), 0n), 0n) == A.AM.copy(Bk.Term.Var{j}, es) : Bk.Term} = {==}
      +eam0 = Equal.trans(Bk.Term, C.Canon.term(El.Term.subst(Bk.Term.Var{j}, A.Ag.terms(es), 0n), 0n), A.AM.copy(Bk.Term.Var{j}, es), Bk.Term.Var{0n}, ecan, eamj)
      +heu = Equal.trans(Bk.Term, A.AM.copy(t, es), C.Canon.term(El.Term.subst(Bk.Term.Var{j}, A.Ag.terms(es), 0n), 0n), Bk.Term.Var{0n}, esub1, eam0)
      +rts : List<&2, Hp.Rt> = Con{Hp.Rt{nc, 0n, A.AM.copy(t, es)}, rs}
      +chs2 : List<&2, Hp.Ch> = Con{Hp.Ch{ce, es}, chs}
      +hY = Equal.trans(Bool,
        Hp.H(x, Y, Con{nc, L}, rts, fs, chs2),
        Hp.H(x, Y, Con{nc, L}, Con{Hp.Rt{nc, 0n, Bk.Term.Var{0n}}, rs}, fs, Con{Hp.Ch{ce, es}, chs}), True{},
        Equal.cong(Bk.Term, Bool,
          z => Hp.H(x, Y, Con{nc, L}, Con{Hp.Rt{nc, 0n, z}, rs}, fs, Con{Hp.Ch{ce, es}, chs}),
          A.AM.copy(t, es), Bk.Term.Var{0n}, heu), hY0)
      +hrl : {Nat.is_lt(3n, List.length(&2, U32, Lg.St.regs(S1))) == True{} : Bool} = {==}
      +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, 3n), List.get(&2, U32, Lg.St.regs(s2), 3n), Some{nc},
        P.cp.reg_regs(s2, 3n),
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(s2), 3n),
          List.get(&2, U32, List.set(&2, U32, Lg.St.regs(S1), 3n, nc), 3n), Some{nc},
          Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 3n), Lg.St.regs(s2),
            List.set(&2, U32, Lg.St.regs(S1), 3n, nc), hregs),
          Equal.trans(Maybe<&2, U32>,
            List.get(&2, U32, List.set(&2, U32, Lg.St.regs(S1), 3n, nc), 3n),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(3n, 3n), Some{nc}, List.get(&2, U32, Lg.St.regs(S1), 3n)), Some{nc},
            K.list.get_set(U32, Lg.St.regs(S1), 3n, nc, 3n, hrl),
            s.pick_t(Maybe<&2, U32>, Nat.is_eq(3n, 3n), Some{nc}, List.get(&2, U32, Lg.St.regs(S1), 3n), K.nat.is_eq_refl(3n)))))
      +hfixOk2 : {Lg.St.fixed(s2) == Lg.St.fixed(so) : Lg.St.Fixed} = hfix2
      +houtOk2 : {Lg.St.out(s2) == Lg.St.out(so) : List<&2, Word(8n)>} = hout2
      +houtnOk2 : {Lg.St.outn(s2) == Lg.St.outn(so) : U32} = houtn2
      +hagr2 = Equal.trans(Bool, Hp.Agree(L, cellsO, cells2), Hp.Agree(L, Lg.St.cells(S1), cells2), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, z, cells2), cellsO, Lg.St.cells(S1), Equal.sym(Cr.Cir.Cells, Lg.St.cells(S1), cellsO, eS1cells)), hagr)
      +len = List.length(&2, U32, L)
      +hle = P.cp.fromT(Nat.is_le(1n+len, Nat.add(len, R.Copy.cells(t))),
        N.le_trans(1n+len, Nat.add(len, 1n), Nat.add(len, R.Copy.cells(t)),
          N.le_succ_add(len), N.add_mono(len, len, 1n, R.Copy.cells(t), N.le_refl(len), s.cells_ge1(t))))
      +hhwO : {R.Hw(so, s2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} = hhw
      +hhw2 = s.hw_n_mono(so, s2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L),
        Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t))), s.len1_le_add_cells(L, t), hhwO)
      +hstat2 : {Nat.is_le(R.Stat(s2), R.Stat(so)) == True{} : Bool} = hstat
      +hok = P.cp.and6_i(Bool.not(U32.is_zero(nc)),
        Hp.H(x, Y, Con{nc, L}, rts, fs, chs2),
        Hp.Agree(L, cellsO, cells2),
        Nat.is_le(List.length(&2, U32, Con{nc, L}), Nat.add(List.length(&2, U32, L), R.Copy.cells(t))),
        R.Hw(so, s2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.add(1n, R.Copy.cells(t)))),
        Nat.is_le(R.Stat(s2), R.Stat(so)),
        K.bool.not_f(U32.is_zero(nc), hnzY), hY, hagr2, hle, hhw2, hstat2)
      (nc, (Con{nc, L}, (hr3, (hfixOk2, (houtOk2, (houtnOk2, hok))))))


def s.reg_S0_0(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) ->
  {Lg.Reg(s.S0(st, c, ce, cl), 0n) == Some{c} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.reg_S0_2(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) ->
  {Lg.Reg(s.S0(st, c, ce, cl), 2n) == Some{cl} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.reg_S1_12(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) ->
  {Lg.Reg(s.S1(st, c, ce, cl), 12n) == Some{Hp.Fd(2n, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.reg_S1_2(+st: Cr.Cir.State, +c: U32, +ce: U32, +cl: U32) ->
  {Lg.Reg(s.S1(st, c, ce, cl), 2n) == Some{cl} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.with_regs_S1t(+st: Cr.Cir.State, +c: U32, +ce: U32, +es: List<&2, A.Ag>) ->
  {P.cp.with_regs(s.S1t(st, c, ce, es), Lg.St.regs(st)) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def s.var_false(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 0 : U32},
  +hge: {U32.is_lt(Hp.Fd(2n, Lg.St.cells(st), c), U32.from_nat(List.length(&2, A.Ag, es))) == False{} : Bool},
  +hbytes: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.poison(3n), s.S1t(st, c, ce, es), b,
    st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +S1 = s.S1t(st, c, ce, es)
  +hroomO = HpC.cnt.h.room(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)
  +hsw = s.with_regs_S1t(st, c, ce, es)
  +hroom1 = Equal.trans(Bool, Hp.Room(x, P.cp.with_regs(S1, Lg.St.regs(st)), L), Hp.Room(x, st, L), True{},
    Equal.cong(Cr.Cir.State, Bool, z => Hp.Room(x, z, L), P.cp.with_regs(S1, Lg.St.regs(st)), st, hsw), hroomO)
  +cl0 = U32.from_nat(List.length(&2, A.Ag, es))
  +hr1 = s.lt_nregs(S1, 3n, {==}, s.nregs_set_eq(s.S0(st, c, ce, cl0), 12n,
    Hp.Fd(2n, Lg.St.cells(st), c), s.nregs_s0(st, c, ce, cl0)))
  +hns1 : {U32.is_ne(U32.and(Mc.T.var(), Mc.F.static()), 0) == False{} : Bool} = {==}
  +f0 = Mc.M.c(Mc.T.var())
  +f1 = Mc.M.c(1)
  +f2 = Mc.M.c(0)
  +f3 = Mc.M.c(0)
  +h0 : {Cr.Cir.eval.in(True{}, f0, S1) == Some{Mc.T.var()} : Maybe<&2, U32>} = {==}
  +h1 : {Cr.Cir.eval.in(True{}, f1, S1) == Some{1} : Maybe<&2, U32>} = {==}
  +h2 : {Cr.Cir.eval.in(True{}, f2, S1) == Some{0} : Maybe<&2, U32>} = {==}
  +h3 : {Cr.Cir.eval.in(True{}, f3, S1) == Some{0} : Maybe<&2, U32>} = {==}

  Lg.tot.of_wp.go(funcs, True{}, Mc.M.poison(3n), S1, b,
    h => y => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, y), Lg.No,
    P.cp.wp_make_room(funcs, 3n, f0, f1, f2, f3, x, S1, Lg.St.regs(st), L, b,
      h => y => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, y), Lg.No,
      Mc.T.var(), 1, 0, 0, h0, h1, h2, h3, hr1, hroom1, hns1, hbytes,
      st2 => nc => hregs => hcells => hroom2 => hfresh => hown => hagr => hnx => hhw => hstat => hfix => hout => houtn => hnc => hfree2 => hnext2 =>
        s.var_false_k(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hcell, hall, hb, hfv, htg, hge,
          st2, nc, hregs, hcells, hroom2, hfresh, hown, hagr, hnx, hhw, hstat, hfix, hout, houtn, hnc, hfree2, hnext2)))

def s.tot_seq_nop(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +s: Cr.Cir.Stmt, +b: Nat,
  -Q: Cr.Cir.State -> Type, t: Lg.Tot.go(funcs, True{}, s, st, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{s, Cr.Cir.Stmt.nop{}}, st, b, Q, Lg.No):
  Lg.tot.seq.go(funcs, True{}, s, Cr.Cir.Stmt.nop{}, st, b, Q, Lg.No,
    Lg.tot.wk.go(funcs, True{}, s, st, b, b, Q, sx => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, sx, b, Q, Lg.No),
      Lg.No, Lg.No, P.cp.nat_le_refl(b), sx => q => P.cp.tot_nop(funcs, True{}, sx, b, Q, q), k => sx => h => h, t))

def s.var_if(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 0 : U32},
  +hbytes: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), s.then_body(), Mc.M.poison(3n)),
    s.S1t(st, c, ce, es), b, st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +S1 = s.S1t(st, c, ce, es)
  +cl = U32.from_nat(List.length(&2, A.Ag, es))
  +F2 = Hp.Fd(2n, Lg.St.cells(st), c)
  +hreg12 : {Lg.Reg(S1, 12n) == Some{F2} : Maybe<&2, U32>} = s.reg_S1_12(st, c, ce, cl)
  +hreg2 : {Lg.Reg(S1, 2n) == Some{cl} : Maybe<&2, U32>} = s.reg_S1_2(st, c, ce, cl)
  +e12 = P.cp.eval_reg_eq(True{}, 12n, S1, F2, hreg12)
  +e2 = P.cp.eval_reg_eq(True{}, 2n, S1, cl, hreg2)
  +hcond : {Cr.Cir.eval.in(True{}, Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), S1) == Some{Bool.to_u32(U32.is_lt(F2, cl))} : Maybe<&2, U32>} =
    P.cp.eval_op(True{}, Cr.Cir.Op.lt_u{}, Mc.M.g(12n), Mc.M.g(2n), S1, F2, cl, e12, e2)
  -Qf = {sx => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sx) : Cr.Cir.State -> Type}
  +v = Bool.to_u32(U32.is_lt(F2, cl))
  +hbz = P.cp.bool_to_u32_is_zero(U32.is_lt(F2, cl))
  pick = K.bool.case(U32.is_zero(v),
    Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), Mc.M.poison(3n), s.then_body()), S1, b, Qf, Lg.No),
    hz => (
      +ezb = Equal.trans(Bool, U32.is_zero(v), U32.is_zero(Bool.to_u32(U32.is_lt(F2, cl))), Bool.not(U32.is_lt(F2, cl)),
        {==}, hbz)
      +hnf = Equal.trans(Bool, Bool.not(U32.is_lt(F2, cl)), U32.is_zero(v), True{},
        Equal.sym(Bool, U32.is_zero(v), Bool.not(U32.is_lt(F2, cl)), ezb), hz)
      +hge : {U32.is_lt(F2, cl) == False{} : Bool} = K.bool.not_t(U32.is_lt(F2, cl), hnf)
      %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
        Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, Mc.M.poison(3n), s.then_body()), S1, b, Qf, Lg.No)
      s.var_false(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hcell, hall, hb, hfv, htg, hge, hbytes)),
    hf => (
      +ezb = Equal.trans(Bool, U32.is_zero(v), U32.is_zero(Bool.to_u32(U32.is_lt(F2, cl))), Bool.not(U32.is_lt(F2, cl)),
        {==}, hbz)
      +hnt = Equal.trans(Bool, Bool.not(U32.is_lt(F2, cl)), U32.is_zero(v), False{},
        Equal.sym(Bool, U32.is_zero(v), Bool.not(U32.is_lt(F2, cl)), ezb), hf)
      +hlt = P.cp.not_f_inv(U32.is_lt(F2, cl), hnt)
      %Equal.sym(Bool, U32.is_zero(v), False{}, hf) :
        Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, Mc.M.poison(3n), s.then_body()), S1, b, Qf, Lg.No)
      s.var_true(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hcell, hall, hb, hfv, htg, hlt)))
  Lg.tot.if.go(funcs, True{}, Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), s.then_body(), Mc.M.poison(3n), S1, b, Qf, Lg.No, v, hcond, pick)

def s.var_body_proof(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 0 : U32},
  +hbytes: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, s.var_body(), s.S0(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es))), b,
    st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +S0 = s.s0(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es)))
  +cl = U32.from_nat(List.length(&2, A.Ag, es))
  +F2 = Hp.Fd(2n, Lg.St.cells(st), c)
  +hreg0 : {Lg.Reg(S0, 0n) == Some{c} : Maybe<&2, U32>} = s.reg_s0(st, c, ce, cl, 0n, {==})
  +hcellS0 = s.is_cell_w(st, s.reg14(c, ce, cl), c, hcell)
  +evset0 = P.cp.eval_field(True{}, 2n, Mc.M.g(0n), S0, c, P.cp.eval_reg_eq(True{}, 0n, S0, c, hreg0), hcellS0)
  +evset : {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), S0) == Some{Hp.Fd(2n, Lg.St.cells(st), c)} : Maybe<&2, U32>} =
    %P.cp.with_regs_cells(st, s.reg14(c, ce, cl)) :
      {Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), S0) == Some{Hp.Fd(2n, _, c)} : Maybe<&2, U32>}
    evset0
  +hl12 : {Nat.is_lt(12n, Lg.St.nregs(S0)) == True{} : Bool} = s.lt_nregs(S0, 12n, {==}, s.nregs_s0(st, c, ce, cl))
  -Qf = {sx => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sx) : Cr.Cir.State -> Type}
  +body_if = Mc.M.if(Mc.M.lt(Mc.M.g(12n), Mc.M.g(2n)), s.then_body(), Mc.M.poison(3n))
  +rest = Mc.M.do([body_if])
  Lg.tot.seq.go(funcs, True{}, Mc.M.set(12n, Mc.M.f(2n, Mc.M.g(0n))), rest, S0, b, Qf, Lg.No,
    Lg.tot.of_wp.go(funcs, True{}, Mc.M.set(12n, Mc.M.f(2n, Mc.M.g(0n))), S0, b,
      h => y => Lg.Tot.go(funcs, True{}, rest, y, b, Qf, Lg.No), Lg.No,
      P.cp.wp_set(funcs, True{}, 12n, Mc.M.f(2n, Mc.M.g(0n)), S0, b,
        h => y => Lg.Tot.go(funcs, True{}, rest, y, b, Qf, Lg.No), Lg.No,
        F2, evset, hl12,
        s.tot_seq_nop(funcs, s.S1t(st, c, ce, es), body_if, b, Qf,
          s.var_if(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hcell, hall, hb, hfv, htg, hbytes)))))


def s.slow_dispatch(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +t: Bk.Term, +ce: U32, +es: List<&2, A.Ag>, +c: U32, +d0: Nat, +b: Nat,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}) == True{} : Bool},
  +hheld: {Hp.V.Held(x, st, L, c, d0, t) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hfv: {U32.is_eq(Hp.Fv(Lg.St.cells(st), c), 0) == False{} : Bool},
  +hbytes: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  build: @+hf: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.var()) == False{} : Bool} ->
    Lg.Tot.go(funcs, True{}, s.build_body(), s.S0(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es))), b,
      st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No)) ->
  Lg.Tot.go(funcs, True{}, s.slow_body(), s.S0(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es))), b,
    st2 => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, st2), Lg.No):
  +cl = U32.from_nat(List.length(&2, A.Ag, es))
  +S0 = s.S0(st, c, ce, cl)
  +hreg0 : {Lg.Reg(S0, 0n) == Some{c} : Maybe<&2, U32>} = s.reg_s0(st, c, ce, cl, 0n, {==})
  +hcellS0 = s.is_cell_w(st, s.reg14(c, ce, cl), c, hcell)
  +etag0 = s.eval_tag(True{}, 0n, S0, c, hreg0, hcellS0)
  +etag : {Cr.Cir.eval.in(True{}, Mc.M.tag(Mc.M.g(0n)), S0) == Some{Hp.Tg(Lg.St.cells(st), c)} : Maybe<&2, U32>} =
    %P.cp.with_regs_cells(st, s.reg14(c, ce, cl)) :
      {Cr.Cir.eval.in(True{}, Mc.M.tag(Mc.M.g(0n)), S0) == Some{Hp.Tg(_, c)} : Maybe<&2, U32>}
    etag0
  +hcond : {Cr.Cir.eval.in(True{}, s.c1(), S0) == Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.var()))} : Maybe<&2, U32>} =
    P.cp.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(0n)), Mc.M.c(Mc.T.var()), S0,
      Hp.Tg(Lg.St.cells(st), c), Mc.T.var(), etag, {==})
  +bt = U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.var())
  +v = Bool.to_u32(bt)
  +hbz = P.cp.bool_to_u32_is_zero(bt)
  -Qf = {sx => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sx) : Cr.Cir.State -> Type}
  Lg.tot.if.go(funcs, True{}, s.c1(), s.var_body(), s.build_body(), S0, b, Qf, Lg.No, v, hcond,
    K.bool.case(bt, Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), s.build_body(), s.var_body()), S0, b, Qf, Lg.No),
      ht => (
        +hz = Equal.trans(Bool, U32.is_zero(v), Bool.not(bt), False{}, hbz,
          Equal.cong(Bool, Bool, z => Bool.not(z), bt, True{}, ht))
        %Equal.sym(Bool, U32.is_zero(v), False{}, hz) :
          Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, s.build_body(), s.var_body()), S0, b, Qf, Lg.No)
        s.var_body_proof(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d0, b, hs, hheld, hcell, hall, hb, hfv,
          HpV.agree.u32.cmp.eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.var(), ht), hbytes)),
      hf => (
        +hz = Equal.trans(Bool, U32.is_zero(v), Bool.not(bt), True{}, hbz,
          Equal.cong(Bool, Bool, z => Bool.not(z), bt, False{}, hf))
        %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
          Lg.Tot.go(funcs, True{}, Bool.pick(Cr.Cir.Stmt, _, s.build_body(), s.var_body()), S0, b, Qf, Lg.No)
        build(hf))))

def R.copy.spec(extra, x, st, L, rs, fs, chs, wt, c, t, ce, es, hs, hc, he, hb):
  +funcs = R.Funcs(extra)
  +d = R.Copy.depth(wt)
  +b = R.Copy.budget(x, L, t, es)
  +S0 = s.S0(st, c, ce, U32.from_nat(List.length(&2, A.Ag, es)))
  -Qf = {sx => P.cp.FPost(x, st, L, rs, fs, chs, t, ce, es, sx) : Cr.Cir.State -> Type}
  P.cp.copy_spec_of(extra, x, st, L, rs, fs, chs, wt, c, t, ce, es, hs, hc, he, hb,
    hheld => hall => hds => hfv => hv =>
      +hroom = PR.pr.h_room(x, st, L, rs, fs, Con{Hp.Ch{ce, es}, chs}, hs)
      +hcell = PR.pr.in_is_cell(x, st, L, c, hroom, s.held_in(x, st, L, c, d, t, hheld))
      %Equal.sym(Cr.Cir.Stmt, P.cp.fn_body(Mc.Fn.copy_slow()), s.slow_body(), s.body_eq()) :
        Lg.Tot.go(funcs, True{}, _, S0, b, Qf, Lg.No)
      s.slow_dispatch(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d, b, hs, hheld, hcell, hall, hb, hfv,
        s.bytes_budget_le(x, L, t, es), hf => (
          %s.build_eq() : Lg.Tot.go(funcs, True{}, _, S0, b, Qf, Lg.No)
          LP.lp.top(funcs, x, st, L, rs, fs, chs, t, ce, es, c, d, hs, hheld, hcell, hall, hds, hb, hfv, hf,
            s.bytes_budget_le(x, L, t, es)))))
